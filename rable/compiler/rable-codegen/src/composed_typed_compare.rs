//! Fallible reference/byte/decoder correspondence for the closed composed
//! typed graph. A caller must bind the supplied capture to its own identical
//! retained compiler image. This is finite evidence only, not executable
//! authority, publication permission, host access, or a new source profile.
use rable_logic::{
    ByteMutationEvent as M, ByteSequenceEvent as E, ComposedByteCompletion, ComposedByteEvent as C,
    ComposedByteOwner, ComposedByteReturn, ComposedByteStep, ComposedMachineAbi,
    ComposedMachinePhase, PackedSequenceCopy, PreparedComposedTypedMachineLayout,
    SequenceByteError, SequenceByteSnapshot, SequenceGrowthOutcome, SequenceModuleArgument,
    SequenceModuleEvent, SequenceModuleObservation, SequenceModuleResult, SequenceModuleSite,
    SequenceOwnerSnapshot, SequenceSite, TypedByteOwnerSnapshot, evaluate_composed_byte_graph,
};
use rable_mir::{
    Ty,
    owned_sequence::{self as ir, CallDest, LocalKind, Value},
};
use rable_semantics::{
    ComposedMutationBoundary, ComposedMutationFixturePlan, ComposedTypedAbi,
    ComposedTypedCopyBinding, ComposedTypedEvent, ComposedTypedFixturePlan,
    ComposedTypedObservation, ComposedTypedOwnerBinding, ComposedTypedPhase,
    ResourceFixtureAllocation as A, ResourceFixturePrimitive as P, ResourceFixtureSnapshot,
    ResourceGraphEvent, ResourceGraphValue, TypedGraphShape, TypedSampleCopy,
    TypedSampleCopyObservation, TypedSampleOwner,
    owned_sequence_reference::{
        Event, Incomplete, ModuleArgument, ModuleCompletion, ModuleEvent, ModuleReport,
        ModuleResult, ModuleSite, ModuleSnapshot, Snapshot, TypedValue, run_module,
    },
    resource_reference::ReserveResponse as R,
};
use std::collections::{BTreeMap, BTreeSet};
type Result<T> = std::result::Result<T, String>;
macro_rules! need {
    ($cond:expr) => {
        if !$cond {
            return Err(format!(
                "composed typed mismatch line {}: {}",
                line!(),
                stringify!($cond)
            ));
        }
    };
}
macro_rules! same {
    ($a:expr,$b:expr) => {
        if (&$a) != (&$b) {
            return Err(format!(
                "composed typed mismatch line {}: {} != {}",
                line!(),
                stringify!($a),
                stringify!($b)
            ));
        }
    };
}
#[path = "composed_mutation_compare.rs"]
mod mutation;
#[cfg(any(test, feature = "own-o0-effects-experimental"))]
pub(crate) use mutation::check_descriptor_mixed;
pub(super) use mutation::compare_mixed_all;
fn narrow(n: usize) -> Result<u16> {
    u16::try_from(n).map_err(|_| "numeric source role outside bound".into())
}
fn identity(n: u64) -> Result<u64> {
    n.checked_add(1)
        .ok_or("normalized owner identity overflow".into())
}
fn site(s: ModuleSite) -> SequenceModuleSite {
    SequenceModuleSite {
        function: s.function,
        activation: s.activation,
        site: SequenceSite {
            block: s.block,
            op: s.op,
        },
    }
}
pub(super) fn response(a: A) -> R {
    match a {
        A::Available => R::Available,
        A::Denied => R::Denied,
    }
}
fn scalar_width(ty: &Ty) -> Option<usize> {
    match ty {
        Ty::Bool | Ty::U8 | Ty::I8 => Some(1),
        Ty::U16 | Ty::I16 => Some(2),
        Ty::U32 | Ty::I32 => Some(4),
        Ty::U64 | Ty::I64 => Some(8),
        _ => None,
    }
}
fn shape_meta(ty: &Ty) -> Result<(usize, Vec<u16>)> {
    if let Some(width) = scalar_width(ty) {
        return Ok((width, if *ty == Ty::Bool { vec![0] } else { vec![] }));
    }
    let Ty::Record { fields, .. } = ty else {
        return Err("outside flat Copy profile".into());
    };
    let mut width = 0usize;
    let mut bool_lanes = vec![];
    for (_, field) in fields {
        if *field == Ty::Bool {
            bool_lanes.push(narrow(width)?);
        }
        width = width
            .checked_add(scalar_width(field).ok_or("non-scalar record field")?)
            .ok_or("independent stride overflow")?;
    }
    need!((1..=64).contains(&width));
    Ok((width, bool_lanes))
}
fn ty(module: &ir::SequenceModule, shape: usize) -> Result<&Ty> {
    module.shapes.get(shape).ok_or("source shape absent".into())
}
pub(super) fn stride(module: &ir::SequenceModule, shape: usize) -> Result<usize> {
    Ok(shape_meta(ty(module, shape)?)?.0)
}
// Mathematical signed modular bytes, not the prepared graph's encoder.
fn independent_bytes(ty: &Ty, value: &Value) -> Result<Vec<u8>> {
    let scalar = |n: i128, width: usize| {
        let mut n = n.rem_euclid(1i128 << (8 * width));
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
            same!(name, actual);
            same!(fields.len(), values.len());
            let mut out = vec![];
            for ((_, field), v) in fields.iter().zip(values) {
                out.extend(independent_bytes(field, v)?);
            }
            same!(out.len(), shape_meta(ty)?.0);
            out
        }
        _ => return Err("source value differs from nominal type".into()),
    })
}
pub(super) fn pack(module: &ir::SequenceModule, v: &TypedValue) -> Result<PackedSequenceCopy> {
    Ok(PackedSequenceCopy {
        shape: v.shape,
        bytes: independent_bytes(ty(module, v.shape)?, &v.value)?,
    })
}
pub(super) fn snapshot(
    module: &ir::SequenceModule,
    o: &Snapshot,
) -> Result<TypedByteOwnerSnapshot> {
    need!(o.flavor == ir::OwnerFlavor::Vector);
    let width = stride(module, o.shape)?;
    let capacity = o
        .capacity
        .checked_mul(width as u64)
        .ok_or("source capacity overflow")?;
    need!(capacity <= 64 && o.initialized.len() as u64 <= o.capacity);
    let mut initialized = vec![];
    for v in &o.initialized {
        initialized.extend(independent_bytes(ty(module, o.shape)?, v)?);
    }
    Ok(TypedByteOwnerSnapshot {
        local: o.local,
        identity: o.id.generation(),
        shape: o.shape,
        flavor: o.flavor,
        byte_capacity: capacity,
        initialized,
    })
}
fn legacy_vector_snapshot(
    module: &ir::SequenceModule,
    owner: &Snapshot,
) -> Result<SequenceByteSnapshot> {
    let typed = snapshot(module, owner)?;
    need!(typed.flavor == ir::OwnerFlavor::Vector);
    Ok(SequenceByteSnapshot {
        local: typed.local,
        identity: typed.identity,
        shape: typed.shape,
        byte_capacity: typed.byte_capacity,
        initialized: typed.initialized,
    })
}
fn source_live(
    module: &ir::SequenceModule,
    live: &[ModuleSnapshot],
) -> Result<Vec<ComposedByteOwner>> {
    let mut out = live
        .iter()
        .map(|s| {
            Ok(ComposedByteOwner {
                function: s.function,
                activation: s.activation,
                owner: snapshot(module, &s.owner)?,
            })
        })
        .collect::<Result<Vec<_>>>()?;
    out.sort_by_key(|s| (s.activation, s.function, s.owner.local));
    Ok(out)
}
fn args(
    module: &ir::SequenceModule,
    arguments: &[ModuleArgument],
) -> Result<Vec<TypedByteOwnerSnapshot>> {
    arguments
        .iter()
        .map(|arg| match arg {
            ModuleArgument::Take(s) => snapshot(module, s),
            _ => Err("unexpected nonowner argument".into()),
        })
        .collect()
}
fn event(module: &ir::SequenceModule, event: &ModuleEvent) -> Result<C> {
    Ok(match event {
        ModuleEvent::Enter { caller, arguments } => C::Enter {
            caller: caller.map(site),
            arguments: args(module, arguments)?,
        },
        ModuleEvent::Call {
            callee,
            callee_activation,
            arguments,
            dest: CallDest::Owner(dest),
        } => C::Call {
            callee: *callee,
            callee_activation: *callee_activation,
            arguments: args(module, arguments)?,
            dest: *dest,
        },
        ModuleEvent::Return {
            caller,
            arguments,
            value,
            relation_holds,
        } => {
            need!(*relation_holds);
            C::Return {
                caller: caller.map(site),
                arguments: args(module, arguments)?,
                value: match value {
                    ModuleResult::Copy(v) => ComposedByteReturn::Copy(pack(module, v)?),
                    ModuleResult::Owner(o) => ComposedByteReturn::Owner(snapshot(module, o)?),
                    _ => return Err("unexpected return role".into()),
                },
            }
        }
        ModuleEvent::Resume {
            callee_activation,
            dest: CallDest::Owner(dest),
            value: ModuleResult::Owner(o),
        } => C::Resume {
            callee_activation: *callee_activation,
            dest: *dest,
            owner: snapshot(module, o)?,
        },
        ModuleEvent::Operation(Event::TryPop { owner, dest, old }) => C::Mutation(M::TryPop {
            owner: *owner,
            dest: *dest,
            old: old.as_ref().map(|v| pack(module, v)).transpose()?,
        }),
        ModuleEvent::Operation(Event::TryReplace {
            owner,
            index,
            value,
            dest,
            old,
        }) => C::Mutation(M::TryReplace {
            owner: *owner,
            index: *index,
            value: pack(module, value)?,
            dest: *dest,
            old: old.as_ref().map(|v| pack(module, v)).transpose()?,
        }),
        ModuleEvent::Operation(op) => C::Operation(match op {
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
                retired: legacy_vector_snapshot(module, retired)?,
            },
            Event::TextLen { .. }
            | Event::TextAt { .. }
            | Event::TextAppend { .. }
            | Event::TextConversion { .. } => {
                return Err("unexpected text operation in composed native vector profile".into());
            }
            _ => return Err("unexpected local source op".into()),
        }),
        ModuleEvent::LoanStart { .. } | ModuleEvent::LoanEnd { .. } => {
            return Err("unexpected loan history in composed owner-transfer fixture".into());
        }
        _ => return Err("unexpected source frame event".into()),
    })
}
fn proof_owner(s: &Snapshot) -> Result<SequenceOwnerSnapshot> {
    need!(s.flavor == ir::OwnerFlavor::Vector);
    Ok(SequenceOwnerSnapshot {
        identity: s.id.generation(),
        shape: s.shape,
        flavor: ir::OwnerFlavor::Vector,
        capacity: s.capacity,
        prefix: s.initialized.clone(),
    })
}
fn proof_args(a: &[ModuleArgument]) -> Result<Vec<SequenceModuleArgument>> {
    a.iter()
        .map(|a| match a {
            ModuleArgument::Take(s) => Ok(SequenceModuleArgument::Take(proof_owner(s)?)),
            _ => Err("unexpected proof arg".into()),
        })
        .collect()
}
fn proof_history(source: &ModuleReport) -> Result<SequenceModuleObservation> {
    let ModuleCompletion::Returned(value) = &source.completion else {
        return Err("nonordinary source history".into());
    };
    let mut events = vec![];
    for step in &source.steps {
        need!(
            step.live
                .iter()
                .all(|s| s.owner.flavor == ir::OwnerFlavor::Vector)
        );
        let at = site(step.site);
        match &step.event {
            ModuleEvent::Call {
                callee,
                callee_activation,
                arguments,
                dest,
            } => events.push(SequenceModuleEvent::OwnerCall {
                site: at,
                callee: *callee,
                callee_activation: *callee_activation,
                arguments: proof_args(arguments)?,
                dest: *dest,
            }),
            ModuleEvent::Operation(Event::Reserve {
                response: Some(r), ..
            }) => events.push(SequenceModuleEvent::Growth {
                site: at,
                outcome: match r {
                    R::Available => SequenceGrowthOutcome::Available,
                    R::Denied => SequenceGrowthOutcome::Denied,
                },
            }),
            ModuleEvent::Return {
                caller,
                arguments,
                value,
                relation_holds,
            } => {
                need!(*relation_holds);
                events.push(SequenceModuleEvent::Return {
                    site: at,
                    caller: caller.map(site),
                    arguments: proof_args(arguments)?,
                    return_value: match value {
                        ModuleResult::Owner(s) => SequenceModuleResult::Owner(proof_owner(s)?),
                        ModuleResult::Copy(v) => SequenceModuleResult::Copy {
                            shape: v.shape,
                            value: v.value.clone(),
                        },
                        _ => return Err("unexpected proof return".into()),
                    },
                });
            }
            ModuleEvent::LoanStart { .. } | ModuleEvent::LoanEnd { .. } => {
                return Err("unexpected loan history in composed owner-transfer fixture".into());
            }
            ModuleEvent::Operation(
                Event::TextLen { .. }
                | Event::TextAt { .. }
                | Event::TextAppend { .. }
                | Event::TextConversion { .. },
            ) => return Err("unexpected text operation in composed vector proof history".into()),
            ModuleEvent::Operation(Event::Drop { retired }) => {
                let _ = proof_owner(retired)?;
            }
            ModuleEvent::Enter { arguments, .. } => {
                let _ = proof_args(arguments)?;
            }
            ModuleEvent::Resume {
                value: ModuleResult::Owner(owner),
                ..
            } => {
                let _ = proof_owner(owner)?;
            }
            _ => (),
        }
    }
    Ok(SequenceModuleObservation {
        events,
        return_value: value.clone(),
    })
}
fn owner_bindings(
    module: &ir::SequenceModule,
    owners: &[ComposedByteOwner],
) -> Result<Vec<ComposedTypedOwnerBinding>> {
    owners
        .iter()
        .map(|o| {
            need!(o.owner.flavor == ir::OwnerFlavor::Vector);
            Ok(ComposedTypedOwnerBinding {
                activation: o.activation as u64,
                function: narrow(o.function)?,
                local: narrow(o.owner.local)?,
                shape: narrow(o.owner.shape)?,
                stride: narrow(stride(module, o.owner.shape)?)?,
                id: identity(o.owner.identity)?,
            })
        })
        .collect()
}
fn memory(owners: &[ComposedByteOwner]) -> Result<Vec<ResourceFixtureSnapshot>> {
    let mut out = owners
        .iter()
        .map(|o| {
            need!(o.owner.flavor == ir::OwnerFlavor::Vector);
            Ok(ResourceFixtureSnapshot {
                id: identity(o.owner.identity)?,
                capacity: o.owner.byte_capacity,
                bytes: o.owner.initialized.clone(),
            })
        })
        .collect::<Result<Vec<_>>>()?;
    out.sort_by_key(|o| o.id);
    Ok(out)
}
fn phase(p: ComposedMachinePhase) -> ComposedTypedPhase {
    match p {
        ComposedMachinePhase::Enter => ComposedTypedPhase::Enter,
        ComposedMachinePhase::Local => ComposedTypedPhase::Local,
        ComposedMachinePhase::Call => ComposedTypedPhase::Call,
        ComposedMachinePhase::Return => ComposedTypedPhase::Return,
        ComposedMachinePhase::Resume => ComposedTypedPhase::Resume,
    }
}
struct DescriptorInputs<'a> {
    module: &'a ir::SequenceModule,
    frames: &'a [rable_logic::ComposedMachineFrame],
    bodies: &'a [rable_logic::ComposedByteFrame],
    entry: u16,
    growth: usize,
    events: usize,
    depth: usize,
    activations: usize,
}
fn descriptor_inner(plan: DescriptorInputs<'_>, desc: &ComposedTypedFixturePlan) -> Result<()> {
    let module = plan.module;
    let shapes = module
        .shapes
        .iter()
        .enumerate()
        .map(|(i, ty)| {
            let (width, bool_lanes) = shape_meta(ty)?;
            Ok(TypedGraphShape {
                shape: narrow(i)?,
                width: narrow(width)?,
                bool_lanes,
            })
        })
        .collect::<Result<Vec<_>>>()?;
    same!(desc.shapes, shapes);
    same!(desc.entry, plan.entry);
    same!(usize::from(desc.max_growth_responses), plan.growth);
    same!(desc.event_bound, plan.events);
    same!(desc.max_depth, plan.depth);
    same!(desc.max_activations, plan.activations);
    let mut reachable_functions = BTreeSet::new();
    let mut pending = vec![usize::from(plan.entry)];
    while let Some(function) = pending.pop() {
        if !reachable_functions.insert(function) {
            continue;
        }
        let graph_frame = &plan.bodies[function];
        for &block in plan.frames[function].emission_order() {
            for instruction in &graph_frame.blocks[block].instructions {
                if let rable_logic::ComposedByteInstruction::OwnerCall { callee, .. } = instruction
                {
                    pending.push(*callee);
                }
            }
        }
    }
    same!(desc.frames.len(), reachable_functions.len());
    let mut seen = BTreeSet::new();
    for f in &desc.frames {
        need!(seen.insert(f.function));
        let id = usize::from(f.function);
        need!(reachable_functions.contains(&id));
        let meta = plan.frames.get(id).ok_or("descriptor no source frame")?;
        let source = &module.functions[id];
        let mut owners = vec![];
        let mut copies = vec![];
        let mut word = 0u16;
        for (local, d) in source.locals.iter().enumerate() {
            let local = narrow(local)?;
            match d.kind {
                LocalKind::Shared(_) | LocalKind::Exclusive(_) => {
                    return Err("unexpected loan role in composed owner-transfer descriptor".into());
                }
                LocalKind::Owner(owner) if owner.flavor == ir::OwnerFlavor::Vector => {
                    let shape = owner.shape;
                    owners.push(TypedSampleOwner {
                        local,
                        slot: word,
                        shape: narrow(shape)?,
                        stride: narrow(stride(module, shape)?)?,
                    });
                    word += 1;
                }
                LocalKind::Owner(_) => {
                    return Err("unexpected text role in composed vector descriptor".into());
                }
                LocalKind::Value(shape) => {
                    let width = narrow(stride(module, shape)?)?;
                    copies.push(TypedSampleCopy {
                        local,
                        slot: word,
                        shape: narrow(shape)?,
                        width,
                    });
                    word += width.div_ceil(8);
                }
            }
        }
        same!(f.owners, owners);
        same!(f.copies, copies);
        same!(f.marker_slot, word);
        same!(f.slot_words, word + 1);
        need!(
            f.slot_offset
                .checked_add(8 * u32::from(f.slot_words))
                .is_some_and(|n| n <= f.frame_size)
        );
        let abi = match meta.abi() {
            ComposedMachineAbi::EntryU8 => ComposedTypedAbi::EntryU8,
            ComposedMachineAbi::FreshOwner { shape } => ComposedTypedAbi::FreshOwner {
                shape,
                return_local: meta.unique_return_owner_local().ok_or("nonunique return")?,
            },
            ComposedMachineAbi::TakeReturnOwner { shape, param } => {
                ComposedTypedAbi::TakeReturnOwner {
                    shape,
                    param,
                    return_local: meta.unique_return_owner_local().ok_or("nonunique return")?,
                }
            }
        };
        same!(f.abi, abi);
        let reachable = meta.emission_order();
        let expected = meta
            .markers()
            .filter(|m| reachable.contains(&usize::from(m.site.block)))
            .map(|m| (m.site.block, m.site.op, phase(m.phase), m.value))
            .collect::<BTreeSet<_>>();
        let actual = f
            .markers
            .iter()
            .map(|m| (m.block, m.op, m.phase, m.value))
            .collect::<BTreeSet<_>>();
        same!(actual, expected);
        same!(actual.len(), f.markers.len());
        let expected = meta
            .calls()
            .filter(|c| reachable.contains(&usize::from(c.site.block)))
            .map(|c| {
                Ok((
                    c.site.block,
                    c.site.op.ok_or("call op missing")?,
                    c.callee,
                    c.take,
                    c.dest,
                ))
            })
            .collect::<Result<BTreeSet<_>>>()?;
        let actual = f
            .calls
            .iter()
            .map(|c| (c.block, c.op, c.callee, c.take, c.dest))
            .collect::<BTreeSet<_>>();
        same!(actual, expected);
        same!(actual.len(), f.calls.len());
    }
    Ok(())
}

// Expected primitive groups generated solely from prior source owner words,
// full typed value and the fixed existing abstract byte ABI. The observer
// must supply each actual lane, ordinal and before/after global snapshot.
struct Group<'a, 'b> {
    step: &'a ComposedByteStep,
    primitives: &'a [rable_semantics::TypedSampleCallSite],
    owners: Vec<ComposedTypedOwnerBinding>,
    live: Vec<ResourceFixtureSnapshot>,
    ordinal: usize,
    decoded: &'b mut std::slice::Iter<'a, ComposedTypedEvent>,
    resource: &'b mut Vec<ResourceGraphEvent>,
}
impl Group<'_, '_> {
    fn owner(&self, local: usize) -> Result<ComposedTypedOwnerBinding> {
        self.owners
            .iter()
            .find(|o| {
                o.activation == self.step.site.activation as u64
                    && usize::from(o.function) == self.step.site.function
                    && usize::from(o.local) == local
            })
            .copied()
            .ok_or("expected exact active owner absent".into())
    }
    fn state(&self, id: u64) -> Result<&ResourceFixtureSnapshot> {
        self.live
            .iter()
            .find(|s| s.id == id)
            .ok_or("expected live map absent".into())
    }
    #[allow(
        clippy::too_many_arguments,
        reason = "Specify every expected primitive observation independently"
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
    ) -> Result<()> {
        let Some(ComposedTypedEvent::Primitive(actual)) = self.decoded.next() else {
            return Err("missing expected primitive".into());
        };
        let site = &actual.site;
        need!(self.primitives.contains(site));
        same!(actual.activation, self.step.site.activation as u64);
        same!(usize::from(actual.function), self.step.site.function);
        same!(
            (usize::from(site.block), Some(usize::from(site.instruction))),
            (self.step.site.site.block, self.step.site.site.op)
        );
        same!(usize::from(site.ordinal), self.ordinal);
        same!(site.operation, operation);
        same!(usize::from(site.owner), local);
        same!(site.lane, lane);
        same!(actual.owner_id, id);
        same!(actual.argument, argument);
        same!(actual.result, result);
        same!(actual.owners_before, self.owners);
        same!(actual.before, self.live);
        after.sort_by_key(|s| s.id);
        same!(actual.after, after);
        self.resource.push(ResourceGraphEvent::Primitive {
            operation,
            owner: id,
            argument,
            result,
            before: self.live.clone(),
            after: after.clone(),
        });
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
    ) -> Result<()> {
        self.call(op, local, id, lane, arg, result, self.live.clone())
    }
    fn compare(mut self, event: &E) -> Result<Option<u64>> {
        let mut retired = None;
        match event {
            E::Empty { owner } => {
                need!(self.owner(*owner).is_err());
                let new = self
                    .step
                    .live
                    .iter()
                    .find(|o| {
                        o.activation == self.step.site.activation
                            && o.function == self.step.site.function
                            && o.owner.local == *owner
                    })
                    .ok_or("new active owner absent")?;
                same!(new.owner.byte_capacity, 0);
                need!(new.owner.initialized.is_empty());
                let id = identity(new.owner.identity)?;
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
                    None => need!(*success && target <= cap),
                    Some(r) => {
                        need!(target > cap);
                        same!(*success, *r == R::Available);
                        let mut after = self.live.clone();
                        if *success {
                            after
                                .iter_mut()
                                .find(|s| s.id == id)
                                .ok_or("expected reserve map absent")?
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
                let o = self.owner(*owner)?;
                let id = o.id;
                same!(usize::from(o.shape), value.shape);
                same!(usize::from(o.stride), value.bytes.len());
                let cap = self.state(id)?.capacity;
                let len = self.state(id)?.bytes.len();
                self.same(P::Cap, *owner, id, None, None, cap as i64)?;
                self.same(P::Len, *owner, id, None, None, len as i64)?;
                same!(*success, len + value.bytes.len() <= cap as usize);
                if *success {
                    for (lane, byte) in value.bytes.iter().copied().enumerate() {
                        let mut after = self.live.clone();
                        after
                            .iter_mut()
                            .find(|s| s.id == id)
                            .ok_or("expected push map absent")?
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
                let o = self.owner(*owner)?;
                let id = o.id;
                same!(usize::from(o.shape), value.shape);
                same!(usize::from(o.stride), value.bytes.len());
                let len = self.state(id)?.bytes.len();
                let start = usize::try_from(*index)
                    .ok()
                    .and_then(|i| i.checked_mul(value.bytes.len()))
                    .ok_or("expected read offset overflow")?;
                let end = start
                    .checked_add(value.bytes.len())
                    .ok_or("expected read extent overflow")?;
                same!(
                    self.state(id)?.bytes.get(start..end),
                    Some(value.bytes.as_slice())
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
                let o = self.owner(*owner)?;
                let len = self.state(o.id)?.bytes.len();
                same!(
                    len as u64,
                    length
                        .checked_mul(u64::from(o.stride))
                        .ok_or("length extent overflow")?
                );
                self.same(P::Len, *owner, o.id, None, None, len as i64)?;
            }
            E::Drop { retired: old } => {
                let o = self.owner(old.local)?;
                let id = o.id;
                same!(id, identity(old.identity)?);
                same!(self.state(id)?.capacity, old.byte_capacity);
                same!(self.state(id)?.bytes, old.initialized);
                let after = self.live.iter().filter(|s| s.id != id).cloned().collect();
                self.call(P::Release, old.local, id, None, None, 0, after)?;
                retired = Some(id);
            }
            E::Copy { .. } | E::Project { .. } | E::Move { .. } => (),
            E::Return(_) => return Err("unexpected scalar local return".into()),
        }
        same!(self.live, memory(&self.step.live)?);
        Ok(retired)
    }
}
// Scoped holders use the same physical local byte ABI as owners. This
// separate bridge shares the exact per-lane correspondence without
// admitting a scoped source through the old composed owner profile.
pub(super) fn compare_scoped_local_group<'a>(
    module: &ir::SequenceModule,
    prior: &[ComposedByteOwner],
    step: &'a ComposedByteStep,
    primitives: &'a [rable_semantics::TypedSampleCallSite],
    event: &E,
    decoded: &'a [ComposedTypedEvent],
) -> Result<Vec<ResourceGraphEvent>> {
    let mut decoded = decoded.iter();
    let mut resource = Vec::new();
    Group {
        step,
        primitives,
        owners: owner_bindings(module, prior)?,
        live: memory(prior)?,
        ordinal: 0,
        decoded: &mut decoded,
        resource: &mut resource,
    }
    .compare(event)?;
    need!(decoded.next().is_none());
    Ok(resource)
}
pub(super) fn copy_write(
    module: &ir::SequenceModule,
    step: &ComposedByteStep,
    event: &E,
) -> Result<Option<(usize, PackedSequenceCopy)>> {
    let f = &module.functions[step.site.function];
    let scalar = |dest: usize, value: Value| -> Result<(usize, PackedSequenceCopy)> {
        let Some(LocalKind::Value(shape)) = f.locals.get(dest).map(|d| d.kind) else {
            return Err("expected Copy role absent".into());
        };
        Ok((dest, pack(module, &TypedValue { shape, value })?))
    };
    Ok(match event {
        E::Copy { dest, value } | E::Project { dest, value, .. } | E::At { dest, value, .. } => {
            Some((*dest, value.clone()))
        }
        E::Reserve { success, .. } | E::Push { success, .. } => {
            let dest = match &f.blocks[step.site.site.block].ops
                [step.site.site.op.ok_or("local op site absent")?]
            {
                ir::Op::ReserveTo { success, .. } | ir::Op::Push { success, .. } => *success,
                _ => return Err("expected success local op absent".into()),
            };
            Some(scalar(dest, Value::Bool(*success))?)
        }
        E::Len { dest, length, .. } => Some(scalar(*dest, Value::U64(*length))?),
        _ => None,
    })
}
fn copy_bindings(
    copies: &BTreeMap<(u64, u16, u16), PackedSequenceCopy>,
    destination: Option<(u64, u16, u16)>,
) -> Result<Vec<ComposedTypedCopyBinding>> {
    copies
        .iter()
        .map(|(&(a, f, local), value)| {
            Ok(ComposedTypedCopyBinding {
                activation: a,
                function: f,
                copy: TypedSampleCopyObservation {
                    local,
                    shape: narrow(value.shape)?,
                    bytes: value.bytes.clone(),
                    freshly_written: vec![destination == Some((a, f, local)); value.bytes.len()],
                },
            })
        })
        .collect::<Result<Vec<_>>>()
}
fn compare_decoded(
    module: &ir::SequenceModule,
    source: &[ComposedByteStep],
    descriptor: &ComposedTypedFixturePlan,
    actual: &ComposedTypedObservation,
) -> Result<()> {
    compare_decoded_inner(module, source, descriptor, actual, None)
}
fn compare_decoded_inner(
    module: &ir::SequenceModule,
    source: &[ComposedByteStep],
    descriptor: &ComposedTypedFixturePlan,
    actual: &ComposedTypedObservation,
    mixed: Option<(&ComposedMutationFixturePlan, &[ComposedMutationBoundary])>,
) -> Result<()> {
    let mut mutations = mixed.map(|(_, boundaries)| boundaries.iter());
    let mut decoded = actual.events.iter();
    let mut resource = vec![];
    let mut previous_live = Vec::new();
    let mut copies = BTreeMap::<(u64, u16, u16), PackedSequenceCopy>::new();
    let mut retired = vec![];
    let mut seen = BTreeSet::new();
    for step in source {
        let function = narrow(step.site.function)?;
        let activation = step.site.activation as u64;
        let frame = descriptor
            .frames
            .iter()
            .find(|f| f.function == function)
            .ok_or("expected decoded frame absent")?;
        let mut destination = None;
        let phase = match &step.event {
            C::Enter { arguments, .. } => {
                need!(!copies.keys().any(|(a, _, _)| *a == activation));
                resource.push(ResourceGraphEvent::Enter {
                    activation,
                    function,
                    arguments: arguments
                        .iter()
                        .map(|a| {
                            need!(a.flavor == ir::OwnerFlavor::Vector);
                            Ok(ResourceGraphValue::Owner(identity(a.identity)?))
                        })
                        .collect::<Result<Vec<_>>>()?,
                    state: memory(&step.live)?,
                });
                ComposedTypedPhase::Enter
            }
            C::Operation(event) => {
                let group = Group {
                    step,
                    primitives: &frame.primitives,
                    owners: owner_bindings(module, &previous_live)?,
                    live: memory(&previous_live)?,
                    ordinal: 0,
                    decoded: &mut decoded,
                    resource: &mut resource,
                };
                if let Some(id) = group.compare(event)? {
                    retired.push(id);
                }
                if let Some((local, value)) = copy_write(module, step, event)? {
                    let key = (activation, function, narrow(local)?);
                    copies.insert(key, value);
                    destination = Some(key);
                }
                ComposedTypedPhase::Local
            }
            C::Call { arguments, .. } => {
                need!(
                    arguments
                        .iter()
                        .all(|a| a.flavor == ir::OwnerFlavor::Vector)
                );
                ComposedTypedPhase::Call
            }
            C::Return { arguments, .. } => {
                need!(
                    arguments
                        .iter()
                        .all(|a| a.flavor == ir::OwnerFlavor::Vector)
                );
                ComposedTypedPhase::Return
            }
            C::Resume { owner, .. } => {
                need!(owner.flavor == ir::OwnerFlavor::Vector);
                ComposedTypedPhase::Resume
            }
            C::TextLen { .. }
            | C::TextAt { .. }
            | C::TextAppend { .. }
            | C::TextConversion { .. }
            | C::TextDrop { .. } => {
                return Err("text event outside composed native vector profile".into());
            }
            C::ScopedEnter { .. }
            | C::ScopedCall { .. }
            | C::ScopedReturn { .. }
            | C::ScopedResume { .. }
            | C::LoanStart { .. }
            | C::LoanEnd { .. } => {
                return Err("scoped event outside composed native vector profile".into());
            }
            C::Mutation(event) => {
                let (plan, _) = mixed.ok_or("mutation outside composed native vector profile")?;
                let boundary = mutations
                    .as_mut()
                    .and_then(Iterator::next)
                    .ok_or("missing mutation boundary")?;
                let frame = plan
                    .mutations
                    .iter()
                    .find(|f| f.function == function)
                    .ok_or("missing mutation frame descriptor")?;
                same!(
                    boundary.ordinary_events_before,
                    actual.events.len() - decoded.len()
                );
                let write = mutation::compare_group(
                    module,
                    step,
                    event,
                    frame,
                    boundary,
                    &previous_live,
                    &mut resource,
                )?;
                let dest = write.map(|(local, value)| {
                    let key = (activation, function, local);
                    copies.insert(key, value);
                    key
                });
                same!(boundary.copies, copy_bindings(&copies, dest)?);
                same!(boundary.resource_events_before, resource.len());
                need!(seen.insert((activation, boundary.site.value)));
                previous_live = step.live.clone();
                continue;
            }
        };
        let Some(ComposedTypedEvent::Boundary(actual)) = decoded.next() else {
            return Err("missing exact source marker boundary".into());
        };
        same!(actual.activation, activation);
        same!(actual.function, function);
        need!(frame.markers.contains(&actual.site));
        same!(
            (
                usize::from(actual.site.block),
                actual.site.op.map(usize::from),
                actual.site.phase
            ),
            (step.site.site.block, step.site.site.op, phase)
        );
        need!(seen.insert((activation, actual.site.value)));
        same!(actual.owners, owner_bindings(module, &step.live)?);
        same!(actual.live, memory(&step.live)?);
        same!(actual.resource_event_count, resource.len());
        let expected_copies = copy_bindings(&copies, destination)?;
        same!(actual.copies, expected_copies);
        if let C::Return { value, .. } = &step.event {
            let result = match value {
                ComposedByteReturn::Owner(o) => {
                    need!(o.flavor == ir::OwnerFlavor::Vector);
                    ResourceGraphValue::Owner(identity(o.identity)?)
                }
                ComposedByteReturn::Copy(v) => {
                    let [byte] = v.bytes.as_slice() else {
                        return Err("expected exact scalar u8 return".into());
                    };
                    ResourceGraphValue::Scalar(u64::from(*byte))
                }
                ComposedByteReturn::Unit => {
                    return Err("unexpected composed native unit return".into());
                }
            };
            resource.push(ResourceGraphEvent::Return {
                activation,
                function,
                result,
                state: memory(&step.live)?,
            });
            copies.retain(|(a, _, _), _| *a != activation);
        }
        previous_live = step.live.clone();
    }
    need!(decoded.next().is_none());
    need!(mutations.as_mut().and_then(Iterator::next).is_none());
    need!(copies.is_empty() && previous_live.is_empty());
    same!(actual.resource_events, resource);
    same!(actual.retired, retired);
    Ok(())
}

#[derive(Debug, PartialEq, Eq)]
pub(super) enum CompareFailure {
    Descriptor(String),
    OutsideSchedule,
    SourceRejected(String),
    SourceNonordinary(String),
    /// A finite supplied schedule consumed every response, but did not
    /// complete. Its independent source and byte traces agreed exactly.
    Incomplete {
        consumed: usize,
    },
    Mismatch(String),
    DecoderRejected(String),
    DecoderUnexpectedCompletion,
    DecoderExhaustionMismatch(String),
    Coverage,
}
impl std::fmt::Display for CompareFailure {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Descriptor(e) => write!(f, "composed typed descriptor differs: {e}"),
            Self::OutsideSchedule => {
                write!(f, "composed typed supplied schedule outside sealed bound")
            }
            Self::SourceRejected(e) => write!(f, "composed typed source rejected: {e}"),
            Self::SourceNonordinary(e) => write!(f, "composed typed source nonordinary: {e}"),
            Self::Incomplete { consumed } => write!(
                f,
                "composed typed source and byte schedule incomplete after {consumed} replies"
            ),
            Self::Mismatch(e) => write!(f, "composed typed correspondence mismatch: {e}"),
            Self::DecoderRejected(e) => write!(f, "composed typed decoder rejected: {e}"),
            Self::DecoderUnexpectedCompletion => write!(
                f,
                "composed typed incomplete decoder unexpectedly completed"
            ),
            Self::DecoderExhaustionMismatch(e) => write!(
                f,
                "composed typed exact incomplete decoder rejection differs: {e}"
            ),
            Self::Coverage => write!(
                f,
                "composed typed histories do not cover the exact proof relation"
            ),
        }
    }
}

#[derive(Debug)]
pub(super) struct CompleteObservation {
    pub(super) schedule: Vec<A>,
    pub(super) status: u8,
    pub(super) consumed: usize,
    pub(super) proof: SequenceModuleObservation,
}
type Checked<T> = std::result::Result<T, CompareFailure>;

pub(super) fn check_descriptor(
    plan: &PreparedComposedTypedMachineLayout<'_>,
    descriptor: &ComposedTypedFixturePlan,
) -> Checked<()> {
    descriptor_inner(
        DescriptorInputs {
            module: plan.graph().verified_module().module(),
            frames: plan.frames(),
            bodies: plan.graph().frames(),
            entry: plan.entry(),
            growth: plan.max_growth_responses(),
            events: plan.event_bound(),
            depth: plan.max_depth(),
            activations: plan.max_activations(),
        },
        descriptor,
    )
    .map_err(CompareFailure::Descriptor)
}
fn compare_source_and_byte(
    plan: &PreparedComposedTypedMachineLayout<'_>,
    schedule: &[A],
) -> Checked<(ModuleReport, Vec<ComposedByteStep>)> {
    if schedule.len() > plan.max_growth_responses() || plan.max_growth_responses() > 3 {
        return Err(CompareFailure::OutsideSchedule);
    }
    let graph = plan.graph();
    let verified = graph.verified_module();
    let module = verified.module();
    let logical = schedule.iter().copied().map(response).collect::<Vec<_>>();
    let source = run_module(module, &logical, ir::MAX_WORK as u64)
        .map_err(|why| CompareFailure::SourceRejected(format!("{why:?}")))?;
    // Reject a fault/postcondition/fuel result before the byte or decoder
    // comparison is allowed to be interpreted as an ordinary result.
    if !matches!(
        source.completion,
        ModuleCompletion::Returned(Some(Value::U8(_)))
            | ModuleCompletion::Incomplete(Incomplete::MissingReserveResponse)
    ) {
        return Err(CompareFailure::SourceNonordinary(format!(
            "{:?}",
            source.completion
        )));
    }
    let expected = source
        .steps
        .iter()
        .map(|s| {
            Ok(ComposedByteStep {
                site: site(s.site),
                event: event(module, &s.event)?,
                live: source_live(module, &s.live)?,
            })
        })
        .collect::<Result<Vec<_>>>()
        .map_err(CompareFailure::Mismatch)?;
    let byte = evaluate_composed_byte_graph(graph, &logical);
    let unused = schedule
        .len()
        .checked_sub(source.reserves_consumed)
        .ok_or_else(|| CompareFailure::Mismatch("source consumed beyond schedule".into()))?;
    if byte.responses_consumed != source.reserves_consumed
        || byte.unused_responses != unused
        || byte.steps != expected
        || byte.live != source_live(module, &source.live).map_err(CompareFailure::Mismatch)?
    {
        return Err(CompareFailure::Mismatch(
            "exact source/byte history, live roles, or replies differ".into(),
        ));
    }
    match &source.completion {
        ModuleCompletion::Returned(Some(Value::U8(status)))
            if byte.completion == ComposedByteCompletion::Returned(*status)
                && byte.live.is_empty() => {}
        ModuleCompletion::Incomplete(Incomplete::MissingReserveResponse)
            if unused == 0
                && matches!(
                    byte.completion,
                    ComposedByteCompletion::Stopped {
                        error: SequenceByteError::MissingResponse,
                        ..
                    }
                ) =>
        {
            return Err(CompareFailure::Incomplete {
                consumed: source.reserves_consumed,
            });
        }
        _ => {
            return Err(CompareFailure::Mismatch(
                "source/byte completion class differs".into(),
            ));
        }
    }
    Ok((source, expected))
}
/// Compare one complete schedule. An incomplete or otherwise nonordinary
/// source result is rejected BEFORE the caller's observation callback.
/// The result is evidence of this comparison, never a native-ready token.
pub(super) fn compare_case(
    plan: &PreparedComposedTypedMachineLayout<'_>,
    descriptor: &ComposedTypedFixturePlan,
    schedule: &[A],
    observe: impl FnOnce(&[A]) -> Result<ComposedTypedObservation>,
) -> Checked<CompleteObservation> {
    check_descriptor(plan, descriptor)?;
    let (source, expected) = compare_source_and_byte(plan, schedule)?;
    let ModuleCompletion::Returned(Some(Value::U8(status))) = &source.completion else {
        return Err(CompareFailure::Mismatch(
            "complete source result absent".into(),
        ));
    };
    let status = *status;
    let verified = plan.graph().verified_module();
    let proof = proof_history(&source).map_err(CompareFailure::Mismatch)?;
    if !verified.observations().contains(&proof) {
        return Err(CompareFailure::Coverage);
    }
    let actual = observe(schedule).map_err(CompareFailure::DecoderRejected)?;
    if actual.elf.exit != status
        || actual.elf.exit_arg != u64::from(status)
        || actual.allocations_consumed != source.reserves_consumed
        || actual.unused_allocations != schedule.len() - source.reserves_consumed
    {
        return Err(CompareFailure::Mismatch(
            "exact decoder result or consumed/unused replies differ".into(),
        ));
    }
    compare_decoded(verified.module(), &expected, descriptor, &actual)
        .map_err(CompareFailure::Mismatch)?;
    Ok(CompleteObservation {
        schedule: schedule.to_vec(),
        status,
        consumed: source.reserves_consumed,
        proof,
    })
}

// Current bounded decoder reports a deterministic exhaustion diagnostic.
// Admit exactly that identity, optionally with its existing concrete syscall
// address suffix. This is negative evidence ONLY after independently known
// source/byte exhaustion; malformed instructions, fuel, and generic Err are
// never accepted as an incomplete schedule or an ordinary completion.
fn is_exhausted_diagnostic(actual: &str) -> bool {
    const EXPECTED: &str = "resource fixture allocation schedule exhausted (inconclusive)";
    actual == EXPECTED
        || actual
            .strip_prefix(EXPECTED)
            .and_then(|s| s.strip_prefix(" at 0x"))
            .and_then(|s| s.strip_suffix(" (Syscall)"))
            .is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_hexdigit()))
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

/// Independent all-history gate for the bounded K<=3 profile. Every full
/// length-K choice schedule must complete, and the complete proof relation
/// must be covered exactly. Every shorter prefix (including []) is also
/// checked, but returned facts concern only the full ordinary histories.
/// Callback must observe the same retained captured image, not relink.
pub(super) fn compare_all(
    plan: &PreparedComposedTypedMachineLayout<'_>,
    descriptor: &ComposedTypedFixturePlan,
    mut observe: impl FnMut(&[A]) -> Result<ComposedTypedObservation>,
) -> Checked<Vec<CompleteObservation>> {
    check_descriptor(plan, descriptor)?;
    let k = plan.max_growth_responses();
    if k > 3 {
        return Err(CompareFailure::OutsideSchedule);
    }
    let mut complete = vec![];
    let mut covered = vec![];
    for schedule in schedules(k) {
        let fact = compare_case(plan, descriptor, &schedule, &mut observe)?;
        if fact.schedule != schedule || fact.consumed > k {
            return Err(CompareFailure::Coverage);
        }
        if !covered.contains(&fact.proof) {
            covered.push(fact.proof.clone());
        }
        complete.push(fact);
    }
    let rows = plan.graph().verified_module().observations();
    if complete.len() != 1usize << k
        || covered.len() != rows.len()
        || !rows.iter().all(|r| covered.contains(r))
    {
        return Err(CompareFailure::Coverage);
    }
    for len in 0..k {
        for schedule in schedules(len) {
            match compare_case(plan, descriptor, &schedule, &mut observe) {
                Ok(short) => {
                    if short.schedule != schedule
                        || !complete.iter().any(|full| {
                            full.schedule.starts_with(&short.schedule)
                                && full.consumed == short.consumed
                                && full.status == short.status
                                && full.proof == short.proof
                        })
                    {
                        return Err(CompareFailure::Coverage);
                    }
                }
                Err(CompareFailure::Incomplete { consumed }) if consumed == schedule.len() => {
                    match observe(&schedule) {
                        Err(e) if is_exhausted_diagnostic(&e) => (),
                        Err(e) => return Err(CompareFailure::DecoderExhaustionMismatch(e)),
                        Ok(_) => return Err(CompareFailure::DecoderUnexpectedCompletion),
                    }
                }
                Err(other) => return Err(other),
            }
        }
    }
    Ok(complete)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn vector_projection_rejects_text_snapshot_and_text_event() {
        let source = include_str!("../../rable-logic/tests/fixtures/typed_sample_take_return.rb");
        let module = ir::lower_module(&rable_syntax::parse(source).unwrap()).unwrap();
        let report = run_module(&module, &[R::Available; 3], ir::MAX_WORK as u64).unwrap();
        assert!(proof_history(&report).is_ok());

        let mut bad = report.clone();
        let snapshot = bad
            .steps
            .iter_mut()
            .flat_map(|step| &mut step.live)
            .next()
            .unwrap();
        snapshot.owner.flavor = ir::OwnerFlavor::Utf8Text;
        assert!(proof_history(&bad).is_err());

        let mut bad = report.clone();
        let retired = bad
            .steps
            .iter_mut()
            .find_map(|step| match &mut step.event {
                ModuleEvent::Operation(Event::Drop { retired }) => Some(retired),
                _ => None,
            })
            .unwrap();
        let packed = legacy_vector_snapshot(&module, retired).unwrap();
        assert_eq!(packed.identity, retired.id.generation());
        retired.flavor = ir::OwnerFlavor::Utf8Text;
        assert!(legacy_vector_snapshot(&module, retired).is_err());
        assert!(proof_history(&bad).is_err());

        let mut bad = report;
        let step = bad
            .steps
            .iter_mut()
            .find(|step| matches!(step.event, ModuleEvent::Operation(_)))
            .unwrap();
        step.event = ModuleEvent::Operation(Event::TextLen {
            owner: 0,
            dest: 0,
            length: 0,
        });
        assert!(proof_history(&bad).is_err());
    }

    #[test]
    fn exact_exhaustion_diagnostic_does_not_accept_fuel_or_unrelated_errors() {
        const E: &str = "resource fixture allocation schedule exhausted (inconclusive)";
        assert!(is_exhausted_diagnostic(E));
        assert!(is_exhausted_diagnostic(&format!(
            "{E} at 0x1234ABC (Syscall)"
        )));
        assert!(!is_exhausted_diagnostic(&format!("{E} unknown")));
        assert!(!is_exhausted_diagnostic(
            "model instruction budget exhausted (inconclusive)"
        ));
        assert!(!is_exhausted_diagnostic(&format!("{E} at 0x (Syscall)")));
        assert!(!is_exhausted_diagnostic(&format!("{E} at 0x1234 (Mov)")));
    }
}
