//! Fallible reference/byte/decoder correspondence for the private typed graph.
//! This checks observations, not a native artifact permission. The caller
//! must retain exact image/descriptor binding and must not accept errors as
//! ordinary observations. No host execution or artifact publication here.
use rable_logic::{
    ByteSequenceCompletion, ByteSequenceEvent, ByteSequenceStep, PackedSequenceCopy,
    PreparedTypedMachineLayout, SequenceByteSnapshot, SequenceGrowthOutcome, SequenceModuleEvent,
    SequenceModuleObservation, SequenceModuleResult, SequenceModuleSite, SequenceSite,
    TypedMachineRole, evaluate_byte_sequence_graph,
};
use rable_mir::{
    Ty,
    owned_sequence::{self as ir, LocalKind, Value},
};
use rable_semantics::{
    ResourceFixtureAllocation as A, ResourceFixturePrimitive as P, ResourceFixtureSnapshot,
    TypedGraphFixtureFrame, TypedGraphFixtureObservation, TypedGraphShape, TypedSampleCopy,
    TypedSampleCopyObservation, TypedSampleOwner, TypedSampleOwnerBinding,
    TypedSamplePrimitiveObservation,
    owned_sequence_reference::{
        Event, ModuleCompletion, ModuleEvent, ModuleReport, ModuleResult, Snapshot, TypedValue,
        run_module,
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
        module
            .functions
            .get(module.entry)
            .and_then(|f| f.locals.get(owner.local))
            .map(|l| l.kind),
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
fn source_steps(module: &ir::SequenceModule, source: &ModuleReport) -> R<Vec<ByteSequenceStep>> {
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
                E::Return(pack(module, value)?)
            }
            ModuleEvent::Operation(event) => match event {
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
            },
            _ => return Err("unsupported reference module event".into()),
        };
        let mut live = Vec::new();
        for entry in &step.live {
            require_eq!(entry.function, module.entry);
            require_eq!(entry.activation, 0);
            live.push(snapshot(module, &entry.owner)?);
        }
        live.sort_by_key(|s| s.local);
        steps.push(ByteSequenceStep {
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
fn check_descriptor(
    plan: &PreparedTypedMachineLayout<'_>,
    frame: &TypedGraphFixtureFrame,
) -> R<()> {
    let module = plan.graph().prepared().verified_module().module();
    let mut owners = Vec::new();
    let mut copies = Vec::new();
    require_eq!(module.functions.len(), 1);
    let source = &module.functions[module.entry].locals;
    require_eq!(plan.slots().len(), source.len());
    for (local, slot) in plan.slots().iter().enumerate() {
        let decl = source.get(local).ok_or("missing exact typed owner role")?;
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
            _ => return Err("non-vector or borrowed local in old typed graph".into()),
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
    Ok(())
}

// The expected byte-primitive group is derived from source pre/post state
// and the fixed ABI contract. Intermediate byte prefixes are expected only
// within a successful full element push; no partial source event is invented.
struct Group<'a> {
    site: SequenceSite,
    actual: &'a [TypedSamplePrimitiveObservation],
    frame: &'a TypedGraphFixtureFrame,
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
    fn call(
        &mut self,
        operation: P,
        local: usize,
        id: u64,
        lane: Option<u16>,
        argument: Option<u64>,
        result: i64,
        mut after: Vec<ResourceFixtureSnapshot>,
    ) -> R<()> {
        let observed = self
            .actual
            .get(self.ordinal)
            .ok_or("missing expected primitive")?;
        let site = &observed.site;
        require!(self.frame.calls.contains(site));
        require_eq!(
            (usize::from(site.block), Some(usize::from(site.instruction))),
            (self.site.block, self.site.op)
        );
        require_eq!(usize::from(site.ordinal), self.ordinal);
        require_eq!(site.operation, operation);
        require_eq!(usize::from(site.owner), local);
        require_eq!(site.lane, lane);
        require_eq!(observed.owner_id, id);
        require_eq!(observed.argument, argument);
        require_eq!(observed.result, result);
        require_eq!(observed.owners_before, self.owners);
        require_eq!(observed.before, self.live);
        after.sort_by_key(|s| s.id);
        require_eq!(observed.after, after);
        self.live = after;
        self.ordinal += 1;
        Ok(())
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
    fn compare(
        mut self,
        event: &ByteSequenceEvent,
        post: &[SequenceByteSnapshot],
    ) -> R<Option<u64>> {
        use ByteSequenceEvent as E;
        let mut retired = None;
        match event {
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
    step: &ByteSequenceStep,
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
        E::Copy { dest, value } | E::Project { dest, value, .. } | E::At { dest, value, .. } => {
            Some((*dest, value.clone()))
        }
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
    })
}

pub(super) fn compare_decoded(
    module: &ir::SequenceModule,
    source: &[ByteSequenceStep],
    frame: &TypedGraphFixtureFrame,
    actual: &TypedGraphFixtureObservation,
) -> R<()> {
    require_eq!(actual.boundaries.len(), source.len());
    let mut previous_live = Vec::new();
    let mut copies = BTreeMap::<usize, PackedSequenceCopy>::new();
    let mut previous_count = 0;
    let mut retired = Vec::new();
    let mut observed_sites = BTreeSet::new();
    for (step, boundary) in source.iter().zip(&actual.boundaries) {
        require!(frame.markers.contains(&boundary.site));
        require!(observed_sites.insert((boundary.site.block, boundary.site.instruction)));
        require_eq!(
            (
                usize::from(boundary.site.block),
                boundary.site.instruction.map(usize::from)
            ),
            (step.site.block, step.site.op)
        );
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
            site: step.site,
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
                | Event::Move { .. },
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
#[derive(Debug)]
pub(super) struct CompleteObservation {
    pub(super) schedule: Vec<A>,
    pub(super) status: u8,
    pub(super) consumed: usize,
}
fn compare_one(
    plan: &PreparedTypedMachineLayout<'_>,
    frame: &TypedGraphFixtureFrame,
    schedule: &[A],
    mut observe: impl FnMut(&[A]) -> R<TypedGraphFixtureObservation>,
) -> R<(CompleteObservation, SequenceModuleObservation)> {
    require!(schedule.len() <= plan.max_growth_responses());
    let graph = plan.graph();
    let verified = graph.prepared().verified_module();
    let module = verified.module();
    let logical: Vec<_> = schedule.iter().copied().map(response).collect();
    let source = run_module(module, &logical, ir::MAX_WORK as u64)
        .map_err(|error| format!("typed reference rejected: {error:?}"))?;
    let ModuleCompletion::Returned(Some(Value::U8(status))) = &source.completion else {
        return Err("typed source observation is incomplete or nonordinary".into());
    };
    let status = *status;
    require!(source.live.is_empty() && source.reserves_consumed <= schedule.len());
    let source_proof = proof_observation(&source)?;
    require!(verified.observations().contains(&source_proof));
    let steps = source_steps(module, &source)?;
    let byte = evaluate_byte_sequence_graph(graph, &logical);
    require_eq!(byte.completion, ByteSequenceCompletion::Returned(status));
    require_eq!(byte.steps, steps);
    require!(byte.live.is_empty());
    require_eq!(byte.responses_consumed, source.reserves_consumed);
    require_eq!(
        byte.unused_responses,
        schedule.len() - source.reserves_consumed
    );
    let actual = observe(schedule)?;
    require_eq!(actual.elf.exit_arg, u64::from(status));
    require_eq!(actual.elf.exit, status);
    require_eq!(actual.allocations_consumed, source.reserves_consumed);
    require_eq!(
        actual.unused_allocations,
        schedule.len() - source.reserves_consumed
    );
    compare_decoded(module, &steps, frame, &actual)?;
    Ok((
        CompleteObservation {
            schedule: schedule.to_vec(),
            status,
            consumed: source.reserves_consumed,
        },
        source_proof,
    ))
}
/// Exact complete single history, including a shorter history which really
/// returns. Incomplete source histories reject before any decoded callback.
#[cfg(test)]
pub(super) fn compare_case(
    plan: &PreparedTypedMachineLayout<'_>,
    frame: &TypedGraphFixtureFrame,
    schedule: &[A],
    observe: impl FnMut(&[A]) -> R<TypedGraphFixtureObservation>,
) -> R<CompleteObservation> {
    check_descriptor(plan, frame)?;
    compare_one(plan, frame, schedule, observe).map(|(complete, _)| complete)
}
/// Every full binary history at the sealed maximum K (0..=3), correlated
/// with the exact proof observation set. Early termination preserves precise
/// consumed/unused counts. A result is data only, not executable authority.
pub(super) fn compare_all(
    plan: &PreparedTypedMachineLayout<'_>,
    frame: &TypedGraphFixtureFrame,
    mut observe: impl FnMut(&[A]) -> R<TypedGraphFixtureObservation>,
) -> R<Vec<CompleteObservation>> {
    check_descriptor(plan, frame)?;
    let k = plan.max_growth_responses();
    require!(k <= 3);
    let mut complete = Vec::new();
    let mut covered = Vec::new();
    for mask in 0..(1usize << k) {
        let schedule = (0..k)
            .map(|i| {
                if mask & (1 << i) == 0 {
                    A::Denied
                } else {
                    A::Available
                }
            })
            .collect::<Vec<_>>();
        let (history, proof) = compare_one(plan, frame, &schedule, &mut observe)?;
        if !covered.contains(&proof) {
            covered.push(proof);
        }
        complete.push(history);
    }
    let verified = plan.graph().prepared().verified_module();
    require!(
        verified
            .observations()
            .iter()
            .all(|proof| covered.contains(proof))
    );
    Ok(complete)
}

// Additional original short histories, not a second producer. Every returned
// shorter source case uses the original complete comparator. An incomplete
// case has no full machine observation; only accept the exact negative
// decoder classification after independently checking source/byte prefix.
#[cfg(feature = "own-o0-typed-sequence-profile-model")]
pub(super) fn compare_short(
    plan: &PreparedTypedMachineLayout<'_>,
    frame: &TypedGraphFixtureFrame,
    schedule: &[A],
    mut observe: impl FnMut(&[A]) -> R<TypedGraphFixtureObservation>,
) -> R<Option<CompleteObservation>> {
    use rable_logic::SequenceByteError;
    use rable_semantics::owned_sequence_reference::Incomplete;
    check_descriptor(plan, frame)?;
    require!(schedule.len() < plan.max_growth_responses());
    let graph = plan.graph();
    let module = graph.prepared().verified_module().module();
    let logical = schedule.iter().copied().map(response).collect::<Vec<_>>();
    let source = run_module(module, &logical, ir::MAX_WORK as u64)
        .map_err(|error| format!("typed short reference rejected: {error:?}"))?;
    if matches!(
        source.completion,
        ModuleCompletion::Returned(Some(Value::U8(_)))
    ) {
        return compare_one(plan, frame, schedule, observe).map(|(fact, _)| Some(fact));
    }
    require_eq!(
        source.completion,
        ModuleCompletion::Incomplete(Incomplete::MissingReserveResponse)
    );
    require_eq!(source.reserves_consumed, schedule.len());
    let steps = source_steps(module, &source)?;
    let mut live = Vec::new();
    for entry in &source.live {
        require_eq!(entry.function, module.entry);
        require_eq!(entry.activation, 0);
        live.push(snapshot(module, &entry.owner)?);
    }
    live.sort_by_key(|s| s.local);
    let byte = evaluate_byte_sequence_graph(graph, &logical);
    require_eq!(byte.steps, steps);
    require_eq!(byte.live, live);
    require_eq!(byte.responses_consumed, schedule.len());
    require_eq!(byte.unused_responses, 0);
    let ByteSequenceCompletion::Stopped {
        site,
        error: SequenceByteError::MissingResponse,
    } = byte.completion
    else {
        return Err("typed short source/byte completion class differs".into());
    };
    require!(matches!(
        graph
            .blocks()
            .get(site.block)
            .and_then(|b| site.op.and_then(|op| b.instructions.get(op))),
        Some(rable_logic::ByteSequenceInstruction::Reserve { .. })
    ));
    match observe(schedule) {
        Err(diagnostic) if crate::composed_typed_compare::is_exhausted_diagnostic(&diagnostic) => {
            Ok(None)
        }
        _ => Err("typed short decoder did not reject exact missing response".into()),
    }
}

#[test]
fn independent_reference_packing_covers_all_scalar_widths_and_nominal_identity() {
    for (ty, value, expected) in [
        (Ty::I8, Value::I8(i8::MIN), vec![128]),
        (Ty::I16, Value::I16(i16::MIN), vec![0, 128]),
        (Ty::I32, Value::I32(i32::MIN), vec![0, 0, 0, 128]),
        (
            Ty::I64,
            Value::I64(i64::MIN),
            vec![0, 0, 0, 0, 0, 0, 0, 128],
        ),
        (Ty::I64, Value::I64(-1), vec![255; 8]),
        (Ty::U8, Value::U8(u8::MAX), vec![255]),
        (Ty::U16, Value::U16(u16::MAX), vec![255; 2]),
        (Ty::U32, Value::U32(u32::MAX), vec![255; 4]),
        (Ty::U64, Value::U64(u64::MAX), vec![255; 8]),
        (Ty::Bool, Value::Bool(false), vec![0]),
        (Ty::Bool, Value::Bool(true), vec![1]),
    ] {
        assert_eq!(bytes(&ty, &value).unwrap(), expected);
    }
    let ty = Ty::Record {
        name: "Pair".into(),
        fields: vec![
            ("v".into(), Ty::I8),
            ("valid".into(), Ty::Bool),
            ("n".into(), Ty::U16),
        ],
    };
    let fields = vec![Value::I8(-1), Value::Bool(true), Value::U16(0x0123)];
    assert_eq!(shape_metadata(&ty).unwrap(), (4, vec![1]));
    assert_eq!(
        bytes(
            &ty,
            &Value::Record {
                name: "Pair".into(),
                fields: fields.clone()
            }
        )
        .unwrap(),
        vec![255, 1, 0x23, 1]
    );
    assert!(
        bytes(
            &ty,
            &Value::Record {
                name: "Peer".into(),
                fields
            }
        )
        .is_err()
    );
    assert!(bytes(&Ty::Bool, &Value::U8(1)).is_err());
}
