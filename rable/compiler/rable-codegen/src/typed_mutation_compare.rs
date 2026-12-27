//! Fallible reference/byte/decoder comparison for exact typed mutation plans.
//! This checks observations, not a native artifact permission. The caller
//! must retain exact image/descriptor binding and must not accept errors as
//! ordinary observations. No host execution or artifact publication here.
use rable_logic::{
    ByteMutationEvent, ByteMutationStep, ByteSequenceCompletion, ByteSequenceEvent,
    ByteSequenceInstruction, PackedSequenceCopy, PreparedTypedMutationMachineLayout,
    SequenceByteError, SequenceByteSnapshot, SequenceGrowthOutcome, SequenceModuleEvent,
    SequenceModuleObservation, SequenceModuleResult, SequenceModuleSite, SequenceSite,
    TypedMachineRole,
};
use rable_mir::{
    Ty,
    owned_sequence::{self as ir, LocalKind, Value},
};
use rable_semantics::{
    ResourceFixtureAllocation as A, ResourceFixtureSnapshot, TypedGraphShape,
    TypedMutationCallGuard as G, TypedMutationExitKind as K, TypedMutationFixtureFrame,
    TypedMutationMarkerOutcome as O, TypedMutationObservation, TypedMutationPrimitive as P,
    TypedMutationPrimitiveObservation, TypedMutationSite as S, TypedSampleCopy,
    TypedSampleCopyObservation, TypedSampleOwner, TypedSampleOwnerBinding,
    owned_sequence_reference::{
        Event, Fault, Incomplete, ModuleCompletion, ModuleEvent, ModuleRejected, ModuleReport,
        ModuleResult, ModuleSite, Snapshot, TypedValue, run_module,
    },
    resource_reference::ReserveResponse,
};
use std::collections::{BTreeMap, BTreeSet};

type R<T> = Result<T, String>;

// Fail closed with bounded diagnostics. Do not format arbitrary full traces.
macro_rules! require {
    ($condition:expr $(,)?) => {
        if !$condition {
            return Err(format!(
                "typed graph observation mismatch at line {}: {}",
                line!(),
                stringify!($condition)
            ));
        }
    };
}
macro_rules! require_eq {
    ($left:expr, $right:expr $(, $($context:tt)*)?) => {
        match (&$left, &$right) {
            (left, right) if left == right => (),
            _ => {
                return Err(format!(
                    "typed graph observation mismatch at line {}: {} != {}",
                    line!(),
                    stringify!($left),
                    stringify!($right)
                ))
            }
        }
    };
}
#[cfg(test)]
pub(super) use require;
#[cfg(test)]
pub(super) use require_eq;

fn narrow(n: usize) -> R<u16> {
    u16::try_from(n).map_err(|_| "typed graph descriptor range".into())
}
fn one_based(n: u64) -> R<u64> {
    n.checked_add(1)
        .ok_or_else(|| "typed graph identity range".into())
}

// Independent, mathematical packed representation. This path does not call
// the prepared layout or byte graph encoder. Scalar signed values are encoded
// by the width's modular representation; exact flat nominal field order is
// checked independently against the source shape catalog.
fn scalar_width(ty: &Ty) -> Option<usize> {
    match ty {
        Ty::I8 | Ty::U8 | Ty::Bool => Some(1),
        Ty::I16 | Ty::U16 => Some(2),
        Ty::I32 | Ty::U32 => Some(4),
        Ty::I64 | Ty::U64 => Some(8),
        _ => None,
    }
}
fn shape_metadata(ty: &Ty) -> R<(usize, Vec<u16>)> {
    if let Some(width) = scalar_width(ty) {
        return Ok((width, if *ty == Ty::Bool { vec![0] } else { vec![] }));
    }
    let Ty::Record { fields, .. } = ty else {
        return Err("unsupported reference shape".into());
    };
    require!(!fields.is_empty());
    let mut width = 0usize;
    let mut bool_lanes = Vec::new();
    for (_, field) in fields {
        if *field == Ty::Bool {
            bool_lanes.push(narrow(width)?);
        }
        width = width
            .checked_add(scalar_width(field).ok_or("non-scalar record field")?)
            .ok_or("reference width overflow")?;
        require!(width <= 64);
    }
    Ok((width, bool_lanes))
}
fn bytes(ty: &Ty, value: &Value) -> R<Vec<u8>> {
    let scalar = |n: i128, width: usize| {
        let radix = 1i128 << (width * 8);
        let mut n = n.rem_euclid(radix);
        (0..width)
            .map(|_| {
                let b = (n % 256) as u8;
                n /= 256;
                b
            })
            .collect::<Vec<_>>()
    };
    Ok(match (ty, value) {
        (Ty::I8, Value::I8(n)) => scalar(i128::from(*n), 1),
        (Ty::I16, Value::I16(n)) => scalar(i128::from(*n), 2),
        (Ty::I32, Value::I32(n)) => scalar(i128::from(*n), 4),
        (Ty::I64, Value::I64(n)) => scalar(i128::from(*n), 8),
        (Ty::U8, Value::U8(n)) => scalar(i128::from(*n), 1),
        (Ty::U16, Value::U16(n)) => scalar(i128::from(*n), 2),
        (Ty::U32, Value::U32(n)) => scalar(i128::from(*n), 4),
        (Ty::U64, Value::U64(n)) => scalar(i128::from(*n), 8),
        (Ty::Bool, Value::Bool(b)) => vec![u8::from(*b)],
        (
            Ty::Record { name, fields },
            Value::Record {
                name: actual,
                fields: values,
            },
        ) => {
            require_eq!(name, actual);
            require_eq!(fields.len(), values.len());
            let (width, _) = shape_metadata(ty)?;
            let mut out = Vec::with_capacity(width);
            for ((_, field), value) in fields.iter().zip(values) {
                out.extend(bytes(field, value)?);
            }
            require_eq!(out.len(), width);
            out
        }
        _ => return Err("source value and exact shape differ".into()),
    })
}
fn ty(module: &ir::SequenceModule, shape: ir::ShapeId) -> R<&Ty> {
    module
        .shapes
        .get(shape)
        .ok_or_else(|| "missing reference shape".into())
}
fn stride(module: &ir::SequenceModule, shape: ir::ShapeId) -> R<u64> {
    Ok(shape_metadata(ty(module, shape)?)?.0 as u64)
}
fn pack(module: &ir::SequenceModule, value: &TypedValue) -> R<PackedSequenceCopy> {
    Ok(PackedSequenceCopy {
        shape: value.shape,
        bytes: bytes(ty(module, value.shape)?, &value.value)?,
    })
}
fn snapshot(module: &ir::SequenceModule, owner: &Snapshot) -> R<SequenceByteSnapshot> {
    require_eq!(owner.flavor, ir::OwnerFlavor::Vector);
    require_eq!(
        module.functions[module.entry]
            .locals
            .get(owner.local)
            .map(|d| d.kind),
        Some(LocalKind::Owner(ir::OwnerType::vector(owner.shape)))
    );
    let shape = ty(module, owner.shape)?;
    let width = stride(module, owner.shape)?;
    let byte_capacity = owner
        .capacity
        .checked_mul(width)
        .ok_or("reference capacity overflow")?;
    require!(byte_capacity <= 64 && owner.initialized.len() as u64 <= owner.capacity);
    let mut initialized = Vec::new();
    for value in &owner.initialized {
        initialized.extend(bytes(shape, value)?);
    }
    require!(initialized.len() as u64 <= byte_capacity);
    Ok(SequenceByteSnapshot {
        local: owner.local,
        identity: owner.id.generation(),
        shape: owner.shape,
        byte_capacity,
        initialized,
    })
}
fn source_steps(module: &ir::SequenceModule, source: &ModuleReport) -> R<Vec<ByteMutationStep>> {
    let mut steps = Vec::new();
    for step in &source.steps {
        require_eq!(step.site.function, module.entry);
        require_eq!(step.site.activation, 0);
        use ByteSequenceEvent as E;
        let event = match &step.event {
            ModuleEvent::Enter { caller, arguments } => {
                require!(
                    caller.is_none()
                        && arguments.is_empty()
                        && step.live.is_empty()
                        && steps.is_empty()
                );
                continue;
            }
            ModuleEvent::Return {
                caller,
                arguments,
                value: ModuleResult::Copy(value),
                relation_holds,
            } => {
                require!(caller.is_none() && arguments.is_empty() && *relation_holds);
                ByteMutationEvent::Ordinary(E::Return(pack(module, value)?))
            }
            ModuleEvent::Operation(Event::TryPop { owner, dest, old }) => {
                ByteMutationEvent::TryPop {
                    owner: *owner,
                    dest: *dest,
                    old: old.as_ref().map(|v| pack(module, v)).transpose()?,
                }
            }
            ModuleEvent::Operation(Event::TryReplace {
                owner,
                index,
                value,
                dest,
                old,
            }) => ByteMutationEvent::TryReplace {
                owner: *owner,
                index: *index,
                value: pack(module, value)?,
                dest: *dest,
                old: old.as_ref().map(|v| pack(module, v)).transpose()?,
            },
            ModuleEvent::Operation(event) => ByteMutationEvent::Ordinary(match event {
                Event::Copy { dest, value } => E::Copy {
                    dest: *dest,
                    value: pack(module, value)?,
                },
                Event::Project {
                    source,
                    field,
                    dest,
                    value,
                } => E::Project {
                    source: *source,
                    field: *field,
                    dest: *dest,
                    value: pack(module, value)?,
                },
                Event::Empty { owner } => E::Empty { owner: *owner },
                Event::Reserve {
                    owner,
                    target,
                    response,
                    success,
                } => E::Reserve {
                    owner: *owner,
                    target: *target,
                    response: *response,
                    success: *success,
                },
                Event::Push {
                    owner,
                    value,
                    success,
                } => E::Push {
                    owner: *owner,
                    value: pack(module, value)?,
                    success: *success,
                },
                Event::At {
                    owner,
                    index,
                    dest,
                    value,
                } => E::At {
                    owner: *owner,
                    index: *index,
                    dest: *dest,
                    value: pack(module, value)?,
                },
                Event::Len {
                    owner,
                    dest,
                    length,
                } => E::Len {
                    owner: *owner,
                    dest: *dest,
                    length: *length,
                },
                Event::Move { source, dest, id } => E::Move {
                    source: *source,
                    dest: *dest,
                    identity: id.generation(),
                },
                Event::Drop { retired } => E::Drop {
                    retired: snapshot(module, retired)?,
                },
                _ => return Err("unsupported reference operation".into()),
            }),
            _ => return Err("unsupported reference module event".into()),
        };
        let mut live = Vec::new();
        for entry in &step.live {
            require_eq!(entry.function, module.entry);
            require_eq!(entry.activation, 0);
            live.push(snapshot(module, &entry.owner)?);
        }
        live.sort_by_key(|s| s.local);
        steps.push(ByteMutationStep {
            site: SequenceSite {
                block: step.site.block,
                op: step.site.op,
            },
            event,
            live,
        });
    }
    Ok(steps)
}
fn bindings(
    module: &ir::SequenceModule,
    live: &[SequenceByteSnapshot],
) -> R<Vec<TypedSampleOwnerBinding>> {
    live.iter()
        .map(|s| {
            require_eq!(
                module
                    .functions
                    .get(module.entry)
                    .and_then(|f| f.locals.get(s.local))
                    .map(|l| l.kind),
                Some(LocalKind::Owner(ir::OwnerType::vector(s.shape)))
            );
            Ok(TypedSampleOwnerBinding {
                local: narrow(s.local)?,
                shape: narrow(s.shape)?,
                stride: narrow(stride(module, s.shape)? as usize)?,
                id: one_based(s.identity)?,
            })
        })
        .collect()
}
fn memory(live: &[SequenceByteSnapshot]) -> R<Vec<ResourceFixtureSnapshot>> {
    let mut result = live
        .iter()
        .map(|s| {
            Ok(ResourceFixtureSnapshot {
                id: one_based(s.identity)?,
                capacity: s.byte_capacity,
                bytes: s.initialized.clone(),
            })
        })
        .collect::<R<Vec<_>>>()?;
    result.sort_by_key(|s| s.id);
    Ok(result)
}
pub(super) fn check_descriptor(
    plan: &PreparedTypedMutationMachineLayout<'_>,
    frame: &TypedMutationFixtureFrame,
) -> R<()> {
    let module = plan.verified_module().module();
    let mut owners = Vec::new();
    let mut copies = Vec::new();
    let source = &module
        .functions
        .get(module.entry)
        .ok_or("missing exact mutation entry")?
        .locals;
    require_eq!(plan.slots().len(), source.len());
    for (local, slot) in plan.slots().iter().enumerate() {
        let decl = source.get(local).ok_or("missing exact mutation role")?;
        let role = match decl.kind {
            LocalKind::Value(shape) => TypedMachineRole::Copy {
                shape,
                mutable: decl.mutable,
            },
            LocalKind::Owner(owner) if owner.flavor == ir::OwnerFlavor::Vector => {
                TypedMachineRole::Owner {
                    shape: owner.shape,
                    mutable: decl.mutable,
                }
            }
            _ => return Err("non-vector or borrowed local in typed mutation graph".into()),
        };
        require_eq!(slot.role(), role);
        let local = narrow(local)?;
        let word = narrow((slot.offset() / 8) as usize)?;
        match slot.role() {
            TypedMachineRole::Owner { shape, .. } => owners.push(TypedSampleOwner {
                local,
                slot: word,
                shape: narrow(shape)?,
                stride: narrow(stride(module, shape)? as usize)?,
            }),
            TypedMachineRole::Copy { shape, .. } => {
                let width = stride(module, shape)?;
                require_eq!(u64::from(slot.width()), width);
                copies.push(TypedSampleCopy {
                    local,
                    slot: word,
                    shape: narrow(shape)?,
                    width: narrow(width as usize)?,
                });
            }
        }
    }
    require_eq!(
        frame.profile,
        match plan.profile() {
            rable_logic::TypedMutationProfile::Pop => rable_semantics::TypedMutationProfile::Pop,
            rable_logic::TypedMutationProfile::Mixed =>
                rable_semantics::TypedMutationProfile::Mixed,
            rable_logic::TypedMutationProfile::Replace =>
                rable_semantics::TypedMutationProfile::Replace,
        }
    );
    require_eq!(frame.tag_bound, plan.tag_bound());
    require_eq!(frame.owners, owners);
    require_eq!(frame.copies, copies);
    let shapes = module
        .shapes
        .iter()
        .enumerate()
        .map(|(shape, ty)| {
            let (width, bool_lanes) = shape_metadata(ty)?;
            Ok(TypedGraphShape {
                shape: narrow(shape)?,
                width: narrow(width)?,
                bool_lanes,
            })
        })
        .collect::<R<Vec<_>>>()?;
    require_eq!(frame.shapes, shapes);
    require_eq!(
        usize::from(frame.max_growth_responses),
        plan.max_growth_responses()
    );
    require_eq!(u32::from(frame.marker_slot), plan.frame_bytes() / 8);
    require_eq!(u32::from(frame.slot_words), plan.frame_bytes() / 8 + 1);
    require!(
        frame
            .slot_offset
            .checked_add(8 * u32::from(frame.slot_words))
            .is_some_and(|end| end <= frame.frame_size)
    );
    // Compare the entire captured semantic catalog (independent of the
    // concrete instruction offsets already bound by the emitter/observer).
    let expected_markers = plan
        .markers()
        .map(|m| {
            (
                super::model_site(m.site),
                super::model_outcome(m.outcome),
                m.value,
            )
        })
        .collect::<BTreeSet<_>>();
    let actual_markers = frame
        .markers
        .iter()
        .map(|m| (m.site, m.outcome, m.value))
        .collect::<BTreeSet<_>>();
    require_eq!(actual_markers, expected_markers);
    require_eq!(frame.markers.len(), expected_markers.len());
    let mut expected_calls = Vec::new();
    for site in plan.markers().map(|m| m.site).collect::<BTreeSet<_>>() {
        for c in plan.call_sites(site) {
            expected_calls.push((
                super::model_site(c.site),
                c.ordinal,
                c.owner,
                super::model_primitive(c.primitive),
                c.lane,
                super::model_guard(c.guard),
            ));
        }
    }
    let mut actual_calls = frame
        .calls
        .iter()
        .map(|c| (c.site, c.ordinal, c.owner, c.primitive, c.lane, c.guard))
        .collect::<Vec<_>>();
    actual_calls.sort_by_key(|c| (c.0, c.1));
    expected_calls.sort_by_key(|c| (c.0, c.1));
    require_eq!(actual_calls, expected_calls);
    let mut expected_exits = plan
        .schedule()
        .iter()
        .filter_map(|&b| plan.mutation_exit(b))
        .map(super::exit_descriptor)
        .collect::<Vec<_>>();
    let mut actual_exits = frame.exits.clone();
    expected_exits.sort_by_key(|e| e.block);
    actual_exits.sort_by_key(|e| e.block);
    require_eq!(actual_exits, expected_exits);
    Ok(())
}

// The expected byte-primitive group is derived from source pre/post state
// and the fixed ABI contract. Intermediate byte prefixes are expected only
// within a successful full element push; no partial source event is invented.
struct Group<'a> {
    site: S,
    actual: &'a [TypedMutationPrimitiveObservation],
    frame: &'a TypedMutationFixtureFrame,
    owners: Vec<TypedSampleOwnerBinding>,
    live: Vec<ResourceFixtureSnapshot>,
    ordinal: usize,
}

impl Group<'_> {
    fn owner(&self, local: usize) -> R<TypedSampleOwnerBinding> {
        self.owners
            .iter()
            .find(|o| usize::from(o.local) == local)
            .copied()
            .ok_or_else(|| "missing expected owner binding".into())
    }
    fn state(&self, id: u64) -> R<&ResourceFixtureSnapshot> {
        self.live
            .iter()
            .find(|s| s.id == id)
            .ok_or_else(|| "missing expected map".into())
    }
    #[allow(
        clippy::too_many_arguments,
        reason = "Independently specify every expected ABI call field"
    )]
    fn call_extra(
        &mut self,
        operation: P,
        local: usize,
        id: u64,
        lane: Option<u16>,
        argument: Option<u64>,
        second_argument: Option<u64>,
        result: i64,
        mut after: Vec<ResourceFixtureSnapshot>,
    ) -> R<()> {
        let observed = self
            .actual
            .get(self.ordinal)
            .ok_or("missing expected primitive")?;
        let site = &observed.site;
        require!(self.frame.calls.contains(site));
        require_eq!(site.site, self.site);
        let guard = match (self.site, operation, self.ordinal) {
            (S::Exit { .. }, _, n) if n >= 2 => G::Some,
            (_, P::Grow, _) => G::GrowNeeded,
            (_, P::Push, _) => G::PushFits,
            _ => G::Always,
        };
        require_eq!(site.guard, guard);
        require_eq!(usize::from(site.ordinal), self.ordinal);
        require_eq!(site.primitive, operation);
        require_eq!(usize::from(site.owner), local);
        require_eq!(site.lane, lane);
        require_eq!(observed.owner_id, id);
        require_eq!(observed.argument, argument);
        require_eq!(observed.second_argument, second_argument);
        require_eq!(observed.result, result);
        require_eq!(observed.owners_before, self.owners);
        require_eq!(observed.before, self.live);
        after.sort_by_key(|s| s.id);
        require_eq!(observed.after, after);
        self.live = after;
        self.ordinal += 1;
        Ok(())
    }
    #[allow(
        clippy::too_many_arguments,
        reason = "Each expected ABI word and map is explicit"
    )]
    fn call(
        &mut self,
        operation: P,
        local: usize,
        id: u64,
        lane: Option<u16>,
        argument: Option<u64>,
        result: i64,
        after: Vec<ResourceFixtureSnapshot>,
    ) -> R<()> {
        self.call_extra(operation, local, id, lane, argument, None, result, after)
    }
    fn same(
        &mut self,
        op: P,
        local: usize,
        id: u64,
        lane: Option<u16>,
        arg: Option<u64>,
        result: i64,
    ) -> R<()> {
        self.call(op, local, id, lane, arg, result, self.live.clone())
    }
    fn mutation(
        &mut self,
        owner: usize,
        replacement: Option<(u64, &PackedSequenceCopy)>,
        old: Option<&PackedSequenceCopy>,
    ) -> R<()> {
        let binding = self.owner(owner)?;
        let id = binding.id;
        let width = usize::from(binding.stride);
        let cap = self.state(id)?.capacity;
        let size = self.state(id)?.bytes.len();
        require!(width > 0 && size.is_multiple_of(width));
        self.same(P::Cap, owner, id, None, None, cap as i64)?;
        self.same(P::Len, owner, id, None, None, size as i64)?;
        let start = match replacement {
            None => size.checked_sub(width),
            Some((index, value)) => {
                require_eq!(value.shape, usize::from(binding.shape));
                require_eq!(value.bytes.len(), width);
                // Logical count comparison precedes any multiplication.
                if index < (size / width) as u64 {
                    Some((index as usize) * width)
                } else {
                    None
                }
            }
        };
        let Some(start) = start else {
            require!(old.is_none());
            return Ok(());
        };
        let old = old.ok_or("Some old value missing")?;
        require_eq!(old.shape, usize::from(binding.shape));
        require_eq!(old.bytes.len(), width);
        let end = start + width;
        require_eq!(
            self.state(id)?.bytes.get(start..end),
            Some(old.bytes.as_slice())
        );
        for (lane, byte) in old.bytes.iter().copied().enumerate() {
            self.same(
                P::Read,
                owner,
                id,
                Some(narrow(lane)?),
                Some((start + lane) as u64),
                i64::from(byte),
            )?;
        }
        let expected_len = if let Some((_, replacement)) = replacement {
            for (lane, byte) in replacement.bytes.iter().copied().enumerate() {
                let mut after = self.live.clone();
                after
                    .iter_mut()
                    .find(|s| s.id == id)
                    .ok_or("missing selected map")?
                    .bytes[start + lane] = byte;
                self.call_extra(
                    P::Write,
                    owner,
                    id,
                    Some(narrow(lane)?),
                    Some((start + lane) as u64),
                    Some(u64::from(byte)),
                    0,
                    after,
                )?;
            }
            size
        } else {
            let mut after = self.live.clone();
            after
                .iter_mut()
                .find(|s| s.id == id)
                .ok_or("missing selected map")?
                .bytes
                .truncate(start);
            self.call_extra(
                P::TruncateTail,
                owner,
                id,
                None,
                Some(size as u64),
                Some(width as u64),
                0,
                after,
            )?;
            start
        };
        self.same(P::Len, owner, id, None, None, expected_len as i64)?;
        self.same(P::Cap, owner, id, None, None, cap as i64)
    }
    fn compare(
        mut self,
        event: &ByteMutationEvent,
        post: &[SequenceByteSnapshot],
    ) -> R<Option<u64>> {
        use ByteSequenceEvent as E;
        let mut retired = None;
        match event {
            ByteMutationEvent::TryPop { owner, old, .. } => {
                self.mutation(*owner, None, old.as_ref())?
            }
            ByteMutationEvent::TryReplace {
                owner,
                index,
                value,
                old,
                ..
            } => self.mutation(*owner, Some((*index, value)), old.as_ref())?,
            ByteMutationEvent::Ordinary(event) => match event {
                E::Empty { owner } => {
                    require!(!self.owners.iter().any(|o| usize::from(o.local) == *owner));
                    let new = post
                        .iter()
                        .find(|s| s.local == *owner)
                        .ok_or("missing new owner")?;
                    require_eq!(new.byte_capacity, 0);
                    require!(new.initialized.is_empty());
                    let id = one_based(new.identity)?;
                    let mut after = self.live.clone();
                    after.push(ResourceFixtureSnapshot {
                        id,
                        capacity: 0,
                        bytes: vec![],
                    });
                    self.call(P::New, *owner, id, None, Some(0), id as i64, after)?;
                }
                E::Reserve {
                    owner,
                    target,
                    response,
                    success,
                } => {
                    let binding = self.owner(*owner)?;
                    let id = binding.id;
                    let cap = self.state(id)?.capacity;
                    let target = target
                        .checked_mul(u64::from(binding.stride))
                        .ok_or("reserve width overflow")?;
                    self.same(P::Cap, *owner, id, None, None, cap as i64)?;
                    match response {
                        None => {
                            require!(*success && target <= cap);
                        }
                        Some(response) => {
                            require!(target > cap);
                            require_eq!(*success, *response == ReserveResponse::Available);
                            let mut after = self.live.clone();
                            if *success {
                                after
                                    .iter_mut()
                                    .find(|s| s.id == id)
                                    .ok_or("missing expected map")?
                                    .capacity = target;
                            }
                            self.call(
                                P::Grow,
                                *owner,
                                id,
                                None,
                                Some(target),
                                if *success { 0 } else { -7 },
                                after,
                            )?;
                        }
                    }
                }
                E::Push {
                    owner,
                    value,
                    success,
                } => {
                    let binding = self.owner(*owner)?;
                    let id = binding.id;
                    require_eq!(usize::from(binding.shape), value.shape);
                    require_eq!(usize::from(binding.stride), value.bytes.len());
                    let cap = self.state(id)?.capacity;
                    let len = self.state(id)?.bytes.len();
                    self.same(P::Cap, *owner, id, None, None, cap as i64)?;
                    self.same(P::Len, *owner, id, None, None, len as i64)?;
                    require_eq!(*success, len + value.bytes.len() <= cap as usize);
                    if *success {
                        for (lane, byte) in value.bytes.iter().copied().enumerate() {
                            let mut after = self.live.clone();
                            after
                                .iter_mut()
                                .find(|s| s.id == id)
                                .ok_or("missing expected map")?
                                .bytes
                                .push(byte);
                            self.call(
                                P::Push,
                                *owner,
                                id,
                                Some(narrow(lane)?),
                                Some(u64::from(byte)),
                                0,
                                after,
                            )?;
                        }
                    }
                }
                E::At {
                    owner,
                    index,
                    value,
                    ..
                } => {
                    let binding = self.owner(*owner)?;
                    let id = binding.id;
                    require_eq!(usize::from(binding.shape), value.shape);
                    require_eq!(usize::from(binding.stride), value.bytes.len());
                    let len = self.state(id)?.bytes.len();
                    let start = usize::try_from(*index)
                        .ok()
                        .and_then(|i| i.checked_mul(value.bytes.len()))
                        .ok_or("source read range overflow")?;
                    let end = start
                        .checked_add(value.bytes.len())
                        .ok_or("source read end overflow")?;
                    require_eq!(
                        self.state(id)?
                            .bytes
                            .get(start..end)
                            .ok_or("source read outside initialized prefix")?,
                        value.bytes.as_slice()
                    );
                    self.same(P::Len, *owner, id, None, None, len as i64)?;
                    for (lane, byte) in value.bytes.iter().copied().enumerate() {
                        self.same(
                            P::Read,
                            *owner,
                            id,
                            Some(narrow(lane)?),
                            Some((start + lane) as u64),
                            i64::from(byte),
                        )?;
                    }
                }
                E::Len { owner, length, .. } => {
                    let binding = self.owner(*owner)?;
                    let len = self.state(binding.id)?.bytes.len();
                    require_eq!(
                        len as u64,
                        length
                            .checked_mul(u64::from(binding.stride))
                            .ok_or("length width overflow")?
                    );
                    self.same(P::Len, *owner, binding.id, None, None, len as i64)?;
                }
                E::Drop { retired: old } => {
                    let binding = self.owner(old.local)?;
                    let id = binding.id;
                    require_eq!(id, one_based(old.identity)?);
                    require_eq!(self.state(id)?.bytes, old.initialized);
                    require_eq!(self.state(id)?.capacity, old.byte_capacity);
                    let after = self.live.iter().filter(|s| s.id != id).cloned().collect();
                    self.call(P::Release, old.local, id, None, None, 0, after)?;
                    retired = Some(id);
                }
                E::Copy { .. } | E::Project { .. } | E::Move { .. } | E::Return(_) => (),
            },
        }
        require_eq!(
            self.ordinal,
            self.actual.len(),
            "unexpected issued primitive at {:?}",
            self.site
        );
        require_eq!(self.live, memory(post)?);
        Ok(retired)
    }
}

fn copy_write(
    module: &ir::SequenceModule,
    step: &ByteMutationStep,
) -> R<Option<(usize, PackedSequenceCopy)>> {
    let function = module
        .functions
        .get(module.entry)
        .ok_or("missing exact entry")?;
    let packed_scalar = |dest: usize, value: Value| -> R<(usize, PackedSequenceCopy)> {
        let Some(LocalKind::Value(shape)) = function.locals.get(dest).map(|local| local.kind)
        else {
            return Err("non-copy destination".into());
        };
        Ok((dest, pack(module, &TypedValue { shape, value })?))
    };
    use ByteSequenceEvent as E;
    Ok(match &step.event {
        ByteMutationEvent::TryPop { dest, old, .. }
        | ByteMutationEvent::TryReplace { dest, old, .. } => {
            old.as_ref().map(|v| (*dest, v.clone()))
        }
        ByteMutationEvent::Ordinary(event) => match event {
            E::Copy { dest, value }
            | E::Project { dest, value, .. }
            | E::At { dest, value, .. } => Some((*dest, value.clone())),
            E::Reserve { success, .. } | E::Push { success, .. } => {
                let op = step.site.op.ok_or("missing status operation")?;
                let instruction = function
                    .blocks
                    .get(step.site.block)
                    .and_then(|b| b.ops.get(op))
                    .ok_or("status site outside graph")?;
                let dest = match instruction {
                    ir::Op::ReserveTo { success, .. } | ir::Op::Push { success, .. } => *success,
                    _ => return Err("not status operation".into()),
                };
                Some(packed_scalar(dest, Value::Bool(*success))?)
            }
            E::Len { dest, length, .. } => Some(packed_scalar(*dest, Value::U64(*length))?),
            _ => None,
        },
    })
}

fn compare_decoded(
    module: &ir::SequenceModule,
    source: &[ByteMutationStep],
    frame: &TypedMutationFixtureFrame,
    actual: &TypedMutationObservation,
) -> R<()> {
    require_eq!(actual.boundaries.len(), source.len());
    let mut previous_live = Vec::new();
    let mut copies = BTreeMap::<usize, PackedSequenceCopy>::new();
    let mut previous_count = 0;
    let mut retired = Vec::new();
    let mut observed_sites = BTreeSet::new();
    for (step, boundary) in source.iter().zip(&actual.boundaries) {
        require!(frame.markers.contains(&boundary.site));
        let block = narrow(step.site.block)?;
        let (site, outcome) = match &step.event {
            ByteMutationEvent::TryPop { old, .. } => (
                S::Exit {
                    block,
                    kind: K::Pop,
                },
                if old.is_some() { O::Some } else { O::None },
            ),
            ByteMutationEvent::TryReplace { old, .. } => (
                S::Exit {
                    block,
                    kind: K::Replace,
                },
                if old.is_some() { O::Some } else { O::None },
            ),
            ByteMutationEvent::Ordinary(ByteSequenceEvent::Return(_)) => {
                (S::Return { block }, O::Ordinary)
            }
            ByteMutationEvent::Ordinary(_) => (
                S::Instruction {
                    block,
                    op: narrow(step.site.op.ok_or("missing op")?)?,
                },
                O::Ordinary,
            ),
        };
        require!(observed_sites.insert(site));
        require_eq!(boundary.site.site, site);
        require_eq!(boundary.site.outcome, outcome);
        require_eq!(boundary.owners, bindings(module, &step.live)?);
        require_eq!(boundary.live, memory(&step.live)?);
        let destination = copy_write(module, step)?.map(|(local, value)| {
            copies.insert(local, value);
            local
        });
        let observed_copies: Vec<_> = copies
            .iter()
            .map(|(&local, value)| {
                Ok(TypedSampleCopyObservation {
                    local: narrow(local)?,
                    shape: narrow(value.shape)?,
                    bytes: value.bytes.clone(),
                    freshly_written: vec![destination == Some(local); value.bytes.len()],
                })
            })
            .collect::<R<Vec<_>>>()?;
        require_eq!(
            boundary.copies,
            observed_copies,
            "actual copy frame differs at {:?}",
            step.site
        );
        let group = Group {
            site,
            actual: actual
                .events
                .get(previous_count..boundary.primitive_count)
                .ok_or("invalid boundary primitive range")?,
            frame,
            owners: bindings(module, &previous_live)?,
            live: memory(&previous_live)?,
            ordinal: 0,
        };
        if let Some(id) = group.compare(&step.event, &step.live)? {
            retired.push(id);
        }
        previous_count = boundary.primitive_count;
        previous_live = step.live.clone();
    }
    require_eq!(previous_count, actual.events.len());
    require_eq!(retired, actual.retired);
    require!(previous_live.is_empty());
    Ok(())
}

fn proof_observation(source: &ModuleReport) -> R<SequenceModuleObservation> {
    let mut events = Vec::new();
    for step in &source.steps {
        require!(
            step.live
                .iter()
                .all(|owner| owner.owner.flavor == ir::OwnerFlavor::Vector)
        );
        let site = SequenceModuleSite {
            function: step.site.function,
            activation: step.site.activation,
            site: SequenceSite {
                block: step.site.block,
                op: step.site.op,
            },
        };
        match &step.event {
            ModuleEvent::Operation(Event::Reserve {
                response: Some(outcome),
                ..
            }) => events.push(SequenceModuleEvent::Growth {
                site,
                outcome: match outcome {
                    ReserveResponse::Available => SequenceGrowthOutcome::Available,
                    ReserveResponse::Denied => SequenceGrowthOutcome::Denied,
                },
            }),
            ModuleEvent::Return {
                caller: None,
                arguments,
                value: ModuleResult::Copy(value),
                relation_holds: true,
            } => {
                require!(arguments.is_empty());
                events.push(SequenceModuleEvent::Return {
                    site,
                    caller: None,
                    arguments: Vec::new(),
                    return_value: SequenceModuleResult::Copy {
                        shape: value.shape,
                        value: value.value.clone(),
                    },
                });
            }
            ModuleEvent::Enter {
                caller: None,
                arguments,
            } if arguments.is_empty() => (),
            ModuleEvent::Operation(
                Event::Copy { .. }
                | Event::Project { .. }
                | Event::Empty { .. }
                | Event::Reserve { response: None, .. }
                | Event::Push { .. }
                | Event::At { .. }
                | Event::Len { .. }
                | Event::Move { .. }
                | Event::TryPop { .. }
                | Event::TryReplace { .. },
            ) => (),
            ModuleEvent::Operation(Event::Drop { retired })
                if retired.flavor == ir::OwnerFlavor::Vector => {}
            _ => return Err("non-closed proof reference history".into()),
        }
    }
    let ModuleCompletion::Returned(value) = &source.completion else {
        return Err("reference history not returned".into());
    };
    Ok(SequenceModuleObservation {
        events,
        return_value: value.clone(),
    })
}
fn response(input: A) -> ReserveResponse {
    match input {
        A::Available => ReserveResponse::Available,
        A::Denied => ReserveResponse::Denied,
    }
}
/// A complete checked history is data only. The caller must separately hold
/// the exact immutable linked image and bind its callback and descriptor to it.
#[derive(Debug)]
pub(super) struct CompleteObservation {
    pub schedule: Vec<A>,
    pub status: u8,
    pub consumed: usize,
    proof: SequenceModuleObservation,
}

#[derive(Debug)]
pub(super) struct CompleteCoverage {
    pub full: Vec<CompleteObservation>,
    pub shorter_complete: usize,
    pub shorter_incomplete: usize,
}

#[derive(Debug, Eq, PartialEq)]
pub(super) enum CompareFailure {
    OutsideSchedule,
    Descriptor(String),
    SourceRejected(ModuleRejected),
    SourceFault(Fault),
    SourceIncomplete(Incomplete),
    SourcePostcondition(ModuleSite),
    SourceResult,
    ReferenceMismatch(String),
    ByteMismatch(&'static str),
    Coverage,
    /// Both independent source and byte models stopped for the same missing
    /// allocation response, with exact prior events, live owners and count.
    Incomplete {
        consumed: usize,
    },
    DecoderRejected(String),
    DecoderExhaustionMismatch(String),
    DecoderUnexpectedCompletion,
    Mismatch(String),
}
impl std::fmt::Display for CompareFailure {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(out, "typed mutation comparison: {self:?}")
    }
}
type Checked<T> = Result<T, CompareFailure>;

struct CompleteSource {
    status: u8,
    consumed: usize,
    proof: SequenceModuleObservation,
    steps: Vec<ByteMutationStep>,
}

fn compare_source_and_byte(
    plan: &PreparedTypedMutationMachineLayout<'_>,
    schedule: &[A],
) -> Checked<CompleteSource> {
    if schedule.len() > plan.max_growth_responses() || plan.max_growth_responses() > 3 {
        return Err(CompareFailure::OutsideSchedule);
    }
    let verified = plan.verified_module();
    let module = verified.module();
    let logical: Vec<_> = schedule.iter().copied().map(response).collect();
    let source = run_module(module, &logical, ir::MAX_WORK as u64)
        .map_err(CompareFailure::SourceRejected)?;
    let status = match &source.completion {
        ModuleCompletion::Returned(Some(Value::U8(status))) => *status,
        ModuleCompletion::Returned(_) => return Err(CompareFailure::SourceResult),
        ModuleCompletion::Fault(fault) => return Err(CompareFailure::SourceFault(*fault)),
        ModuleCompletion::Postcondition { site } => {
            return Err(CompareFailure::SourcePostcondition(*site));
        }
        ModuleCompletion::Incomplete(Incomplete::MissingReserveResponse) => {
            let byte = plan.evaluate(&logical);
            let ByteSequenceCompletion::Stopped {
                site,
                error: SequenceByteError::MissingResponse,
            } = byte.completion
            else {
                return Err(CompareFailure::ByteMismatch(
                    "expected exact missing growth response",
                ));
            };
            // The byte stop must be an actual reserve site in the sealed
            // plan, not an arbitrary failure presented as exhaustion.
            if !site
                .op
                .and_then(|op| plan.blocks().get(site.block)?.instructions.get(op))
                .is_some_and(|op| matches!(op, ByteSequenceInstruction::Reserve { .. }))
                || byte.responses_consumed != schedule.len()
                || source.reserves_consumed != schedule.len()
                || byte.unused_responses != 0
            {
                return Err(CompareFailure::ByteMismatch(
                    "missing-response site/count differs",
                ));
            }
            let steps = source_steps(module, &source).map_err(CompareFailure::ReferenceMismatch)?;
            let mut live = source
                .live
                .iter()
                .map(|l| snapshot(module, &l.owner))
                .collect::<R<Vec<_>>>()
                .map_err(CompareFailure::ReferenceMismatch)?;
            live.sort_by_key(|s| s.local);
            if byte.steps != steps || byte.live != live {
                return Err(CompareFailure::ByteMismatch(
                    "incomplete source/byte prefix differs",
                ));
            }
            return Err(CompareFailure::Incomplete {
                consumed: schedule.len(),
            });
        }
        ModuleCompletion::Incomplete(reason) => {
            return Err(CompareFailure::SourceIncomplete(*reason));
        }
    };
    if !source.live.is_empty() || source.reserves_consumed > schedule.len() {
        return Err(CompareFailure::ReferenceMismatch(
            "source completion did not clean up or exceeded schedule".into(),
        ));
    }
    let proof = proof_observation(&source).map_err(CompareFailure::ReferenceMismatch)?;
    if !verified.observations().contains(&proof) {
        return Err(CompareFailure::Coverage);
    }
    let steps = source_steps(module, &source).map_err(CompareFailure::ReferenceMismatch)?;
    let byte = plan.evaluate(&logical);
    if byte.completion != ByteSequenceCompletion::Returned(status)
        || byte.steps != steps
        || !byte.live.is_empty()
        || byte.responses_consumed != source.reserves_consumed
        || byte.unused_responses != schedule.len() - source.reserves_consumed
    {
        return Err(CompareFailure::ByteMismatch(
            "complete source/byte history differs",
        ));
    }
    Ok(CompleteSource {
        status,
        consumed: source.reserves_consumed,
        proof,
        steps,
    })
}

fn compare_one(
    plan: &PreparedTypedMutationMachineLayout<'_>,
    frame: &TypedMutationFixtureFrame,
    schedule: &[A],
    mut observe: impl FnMut(&[A]) -> R<TypedMutationObservation>,
) -> Checked<CompleteObservation> {
    let source = compare_source_and_byte(plan, schedule)?;
    // Only completed source/byte histories reach this callback. It must
    // decode the caller-owned unchanged image bound to this exact frame.
    let actual = observe(schedule).map_err(CompareFailure::DecoderRejected)?;
    if actual.elf.exit_arg != u64::from(source.status)
        || actual.elf.exit != source.status
        || actual.allocations_consumed != source.consumed
        || actual.unused_allocations != schedule.len() - source.consumed
    {
        return Err(CompareFailure::Mismatch(
            "decoded exit or allocation count differs".into(),
        ));
    }
    compare_decoded(
        plan.verified_module().module(),
        &source.steps,
        frame,
        &actual,
    )
    .map_err(CompareFailure::Mismatch)?;
    Ok(CompleteObservation {
        schedule: schedule.to_vec(),
        status: source.status,
        consumed: source.consumed,
        proof: source.proof,
    })
}

/// One exact complete (possibly short) history. Missing responses, unrelated
/// incomplete source, faults and bounds are not decoded as actual results.
pub(super) fn compare_case(
    plan: &PreparedTypedMutationMachineLayout<'_>,
    frame: &TypedMutationFixtureFrame,
    schedule: &[A],
    observe: impl FnMut(&[A]) -> R<TypedMutationObservation>,
) -> Checked<CompleteObservation> {
    check_descriptor(plan, frame).map_err(CompareFailure::Descriptor)?;
    compare_one(plan, frame, schedule, observe)
}

fn schedules(k: usize) -> impl Iterator<Item = Vec<A>> {
    (0..(1usize << k)).map(move |mask| {
        (0..k)
            .map(|i| {
                if mask & (1 << i) == 0 {
                    A::Denied
                } else {
                    A::Available
                }
            })
            .collect()
    })
}

fn is_exhausted_diagnostic(err: &str) -> bool {
    const E: &str = "resource fixture allocation schedule exhausted (inconclusive)";
    err == E
        || err
            .strip_prefix(E)
            .and_then(|s| s.strip_prefix(" at 0x"))
            .and_then(|s| s.strip_suffix(" (Syscall)"))
            .is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_hexdigit()))
}

/// Compare all full and all shorter binary histories K<=3. Require the exact
/// proof observation set, status/consumption/identity of completed prefixes,
/// and exact decoder exhaustion for independently validated missing responses.
/// No result in this coverage grants executable or publication authority.
pub(super) fn compare_all(
    plan: &PreparedTypedMutationMachineLayout<'_>,
    frame: &TypedMutationFixtureFrame,
    mut observe: impl FnMut(&[A]) -> R<TypedMutationObservation>,
) -> Checked<CompleteCoverage> {
    check_descriptor(plan, frame).map_err(CompareFailure::Descriptor)?;
    let k = plan.max_growth_responses();
    if k > 3 {
        return Err(CompareFailure::OutsideSchedule);
    }
    let mut full = Vec::new();
    let mut covered = Vec::new();
    for schedule in schedules(k) {
        let history = compare_one(plan, frame, &schedule, &mut observe)?;
        if history.schedule != schedule || history.consumed > k {
            return Err(CompareFailure::Coverage);
        }
        if !covered.contains(&history.proof) {
            covered.push(history.proof.clone());
        }
        full.push(history);
    }
    let proof = plan.verified_module().observations();
    if full.len() != 1usize << k
        || covered.len() != proof.len()
        || !proof.iter().all(|row| covered.contains(row))
    {
        return Err(CompareFailure::Coverage);
    }
    let mut shorter_complete = 0;
    let mut shorter_incomplete = 0;
    for len in 0..k {
        for schedule in schedules(len) {
            match compare_one(plan, frame, &schedule, &mut observe) {
                Ok(short) => {
                    if short.schedule != schedule
                        || !full.iter().any(|history| {
                            history.schedule.starts_with(&short.schedule)
                                && history.status == short.status
                                && history.consumed == short.consumed
                                && history.proof == short.proof
                        })
                    {
                        return Err(CompareFailure::Coverage);
                    }
                    shorter_complete += 1;
                }
                Err(CompareFailure::Incomplete { consumed }) if consumed == len => {
                    match observe(&schedule) {
                        Err(error) if is_exhausted_diagnostic(&error) => (),
                        Err(error) => return Err(CompareFailure::DecoderExhaustionMismatch(error)),
                        Ok(_) => return Err(CompareFailure::DecoderUnexpectedCompletion),
                    }
                    shorter_incomplete += 1;
                }
                Err(other) => return Err(other),
            }
        }
    }
    if shorter_complete + shorter_incomplete != (1usize << k) - 1 {
        return Err(CompareFailure::Coverage);
    }
    Ok(CompleteCoverage {
        full,
        shorter_complete,
        shorter_incomplete,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn exact_exhaustion_diagnostic_rejects_unrelated_or_malformed_errors() {
        const E: &str = "resource fixture allocation schedule exhausted (inconclusive)";
        assert!(is_exhausted_diagnostic(E));
        assert!(is_exhausted_diagnostic(&format!(
            "{E} at 0x1234ABC (Syscall)"
        )));
        assert!(!is_exhausted_diagnostic(
            "model instruction budget exhausted (inconclusive)"
        ));
        assert!(!is_exhausted_diagnostic(&format!("{E} at 0x (Syscall)")));
        assert!(!is_exhausted_diagnostic(&format!("{E} at 0x1234 (Mov)")));
        assert!(!is_exhausted_diagnostic(&format!("{E} unrelated")));
    }
}
