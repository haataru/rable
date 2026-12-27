//! Independent QA: exact source reference, byte evaluator and decoded machine
//! observations of owner-only calls. No native process or published artifact.
use super::prepare_fixture;
use rable_logic::{
    ByteSequenceEvent as E, ComposedByteCompletion, ComposedByteEvent as C, ComposedByteOwner,
    ComposedByteReturn, ComposedByteStep, ComposedMachineAbi, ComposedMachinePhase,
    PackedSequenceCopy, PreparedComposedTypedMachineLayout, SequenceByteSnapshot,
    SequenceGrowthOutcome, SequenceModuleArgument, SequenceModuleEvent, SequenceModuleObservation,
    SequenceModuleResult, SequenceModuleSite, SequenceOwnerSnapshot, SequenceSite,
    evaluate_composed_byte_graph, prepare_composed_byte_graph,
    prepare_composed_typed_machine_layout, prepare_native_sequence_layout, verify_sequence_module,
};
use rable_mir::{
    Ty,
    owned_sequence::{self as ir, CallDest, LocalKind, Value},
};
use rable_semantics::{
    ComposedTypedAbi, ComposedTypedCopyBinding, ComposedTypedEvent, ComposedTypedFixtureFrame,
    ComposedTypedFixturePlan, ComposedTypedObservation, ComposedTypedOwnerBinding,
    ComposedTypedPhase, ResourceFixtureAllocation as A, ResourceFixturePrimitive as P,
    ResourceFixtureSnapshot, ResourceGraphEvent, ResourceGraphValue, TypedGraphShape,
    TypedSampleCopy, TypedSampleCopyObservation, TypedSampleOwner, model_closed_composed_typed_elf,
    owned_sequence_reference::{
        Event, Incomplete, ModuleArgument, ModuleCompletion, ModuleEvent, ModuleReport,
        ModuleResult, ModuleSite, ModuleSnapshot, Snapshot, TypedValue, run_module,
    },
    resource_reference::ReserveResponse as R,
};
use std::collections::{BTreeMap, BTreeSet};
type Result<T> = std::result::Result<T, String>;
const TAKE: &str = include_str!("../../rable-logic/tests/fixtures/typed_sample_take_return.rb");
const FACTORY: &str =
    include_str!("../../rable-logic/tests/fixtures/typed_sample_fresh_take_return.rb");
const SAMPLE: [u8; 4] = [1, 0, 128, 173];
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
fn response(a: A) -> R {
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
fn stride(module: &ir::SequenceModule, shape: usize) -> Result<usize> {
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
fn pack(module: &ir::SequenceModule, v: &TypedValue) -> Result<PackedSequenceCopy> {
    Ok(PackedSequenceCopy {
        shape: v.shape,
        bytes: independent_bytes(ty(module, v.shape)?, &v.value)?,
    })
}
fn snapshot(module: &ir::SequenceModule, o: &Snapshot) -> Result<SequenceByteSnapshot> {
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
    Ok(SequenceByteSnapshot {
        local: o.local,
        identity: o.id.generation(),
        shape: o.shape,
        byte_capacity: capacity,
        initialized,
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
) -> Result<Vec<SequenceByteSnapshot>> {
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
                retired: snapshot(module, retired)?,
            },
            _ => return Err("unexpected local source op".into()),
        }),
        _ => return Err("unexpected source frame event".into()),
    })
}
fn proof_owner(s: &Snapshot) -> SequenceOwnerSnapshot {
    SequenceOwnerSnapshot {
        identity: s.id.generation(),
        shape: s.shape,
        capacity: s.capacity,
        prefix: s.initialized.clone(),
    }
}
fn proof_args(a: &[ModuleArgument]) -> Result<Vec<SequenceModuleArgument>> {
    a.iter()
        .map(|a| match a {
            ModuleArgument::Take(s) => Ok(SequenceModuleArgument::Take(proof_owner(s))),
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
                        ModuleResult::Owner(s) => SequenceModuleResult::Owner(proof_owner(s)),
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
fn descriptor(
    plan: &PreparedComposedTypedMachineLayout<'_>,
    desc: &ComposedTypedFixturePlan,
) -> Result<()> {
    let module = plan.graph().verified_module().module();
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
    same!(desc.entry, plan.entry());
    same!(
        usize::from(desc.max_growth_responses),
        plan.max_growth_responses()
    );
    same!(desc.event_bound, plan.event_bound());
    same!(desc.max_depth, plan.max_depth());
    same!(desc.max_activations, plan.max_activations());
    let mut reachable_functions = BTreeSet::new();
    let mut pending = vec![usize::from(plan.entry())];
    while let Some(function) = pending.pop() {
        if !reachable_functions.insert(function) {
            continue;
        }
        let graph_frame = &plan.graph().frames()[function];
        for &block in &graph_frame.schedule {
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
        let meta = plan.frames().get(id).ok_or("descriptor no source frame")?;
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
                LocalKind::Owner(shape) => {
                    owners.push(TypedSampleOwner {
                        local,
                        slot: word,
                        shape: narrow(shape)?,
                        stride: narrow(stride(module, shape)?)?,
                    });
                    word += 1;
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
        let reachable = &plan.graph().frames()[id].schedule;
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
    frame: &'a ComposedTypedFixtureFrame,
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
        need!(self.frame.primitives.contains(site));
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
fn copy_write(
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
fn compare_decoded(
    module: &ir::SequenceModule,
    source: &[ComposedByteStep],
    descriptor: &ComposedTypedFixturePlan,
    actual: &ComposedTypedObservation,
) -> Result<()> {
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
                        .map(|a| Ok(ResourceGraphValue::Owner(identity(a.identity)?)))
                        .collect::<Result<Vec<_>>>()?,
                    state: memory(&step.live)?,
                });
                ComposedTypedPhase::Enter
            }
            C::Operation(event) => {
                let group = Group {
                    step,
                    frame,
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
            C::Call { .. } => ComposedTypedPhase::Call,
            C::Return { .. } => ComposedTypedPhase::Return,
            C::Resume { .. } => ComposedTypedPhase::Resume,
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
        let expected_copies = copies
            .iter()
            .map(|(&(a, f, local), value)| {
                Ok(ComposedTypedCopyBinding {
                    activation: a,
                    function: f,
                    copy: TypedSampleCopyObservation {
                        local,
                        shape: narrow(value.shape)?,
                        bytes: value.bytes.clone(),
                        freshly_written: vec![
                            destination == Some((a, f, local));
                            value.bytes.len()
                        ],
                    },
                })
            })
            .collect::<Result<Vec<_>>>()?;
        same!(actual.copies, expected_copies);
        if let C::Return { value, .. } = &step.event {
            let result = match value {
                ComposedByteReturn::Owner(o) => ResourceGraphValue::Owner(identity(o.identity)?),
                ComposedByteReturn::Copy(v) => {
                    let [byte] = v.bytes.as_slice() else {
                        return Err("expected exact scalar u8 return".into());
                    };
                    ResourceGraphValue::Scalar(u64::from(*byte))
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
    need!(copies.is_empty() && previous_live.is_empty());
    same!(actual.resource_events, resource);
    same!(actual.retired, retired);
    Ok(())
}
#[derive(Debug)]
struct Complete {
    status: u8,
    consumed: usize,
    proof: SequenceModuleObservation,
}
fn compare_one(
    plan: &PreparedComposedTypedMachineLayout<'_>,
    descriptor: &ComposedTypedFixturePlan,
    schedule: &[A],
    observe: impl FnOnce(&[A]) -> Result<ComposedTypedObservation>,
) -> Result<Complete> {
    need!(schedule.len() <= plan.max_growth_responses());
    let graph = plan.graph();
    let verified = graph.verified_module();
    let module = verified.module();
    let logical = schedule.iter().copied().map(response).collect::<Vec<_>>();
    let source = run_module(module, &logical, ir::MAX_WORK as u64)
        .map_err(|why| format!("reference rejected: {why:?}"))?;
    let ModuleCompletion::Returned(Some(Value::U8(status))) = &source.completion else {
        return Err("source incomplete or nonordinary; decoder not invoked".into());
    };
    let status = *status;
    need!(source.live.is_empty());
    let proof = proof_history(&source)?;
    need!(verified.observations().contains(&proof));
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
        .collect::<Result<Vec<_>>>()?;
    let byte = evaluate_composed_byte_graph(graph, &logical);
    same!(byte.completion, ComposedByteCompletion::Returned(status));
    same!(byte.responses_consumed, source.reserves_consumed);
    same!(
        byte.unused_responses,
        schedule.len() - source.reserves_consumed
    );
    same!(byte.steps, expected);
    need!(byte.live.is_empty());
    let actual = observe(schedule)?;
    same!(actual.elf.exit, status);
    same!(actual.elf.exit_arg, u64::from(status));
    same!(actual.allocations_consumed, source.reserves_consumed);
    same!(
        actual.unused_allocations,
        schedule.len() - source.reserves_consumed
    );
    compare_decoded(module, &expected, descriptor, &actual)?;
    Ok(Complete {
        status,
        consumed: source.reserves_consumed,
        proof,
    })
}

fn literal_releases(
    actual: &ComposedTypedObservation,
    schedule: &[A],
    factory: bool,
    repeated: bool,
) -> Result<()> {
    let status = if schedule[0] == A::Denied { 17 } else { 173 };
    same!(actual.elf.exit, status);
    let released = actual
        .events
        .iter()
        .filter_map(|e| match e {
            ComposedTypedEvent::Primitive(p) if p.site.operation == P::Release => Some(p),
            _ => None,
        })
        .collect::<Vec<_>>();
    same!(released.len(), if factory { 2 } else { 1 });
    let id = if factory { 2 } else { 1 };
    same!(released[0].owner_id, id);
    let old = released[0]
        .before
        .iter()
        .find(|h| h.id == id)
        .ok_or("literal sample release absent")?;
    if status == 17 {
        need!(old.bytes.is_empty());
        same!(old.capacity, 0);
    } else {
        same!(old.bytes, SAMPLE);
        let grown = schedule[1] == A::Available || (repeated && schedule[2] == A::Available);
        same!(old.capacity, if grown { 8 } else { 4 });
        let calls = actual
            .events
            .iter()
            .filter_map(|e| match e {
                ComposedTypedEvent::Boundary(b) if b.site.phase == ComposedTypedPhase::Call => {
                    Some(b)
                }
                _ => None,
            })
            .collect::<Vec<_>>();
        same!(calls.len(), if factory || repeated { 2 } else { 1 });
        // Every Take boundary after initial population owns the same identity,
        // even in the fixture calling expand twice with distinct activations.
        for b in calls.iter().skip(usize::from(factory)) {
            need!(b.owners.iter().any(|o| o.activation == 0 && o.id == id));
            same!(
                b.live
                    .iter()
                    .find(|h| h.id == id)
                    .ok_or("literal taken owner absent")?
                    .bytes,
                SAMPLE
            );
        }
        if repeated {
            let children = actual
                .resource_events
                .iter()
                .filter_map(|e| match e {
                    ResourceGraphEvent::Enter {
                        activation,
                        function,
                        arguments,
                        ..
                    } if *activation != 0 => Some((*activation, *function, arguments.clone())),
                    _ => None,
                })
                .collect::<Vec<_>>();
            same!(children.len(), 2);
            same!(children[0].0, 1);
            same!(children[1].0, 2);
            same!(children[0].1, children[1].1);
            same!(children[0].2, [ResourceGraphValue::Owner(id)]);
            same!(children[1].2, [ResourceGraphValue::Owner(id)]);
        }
    }
    if factory {
        same!(released[1].owner_id, 1);
        let peer = released[1]
            .before
            .iter()
            .find(|h| h.id == 1)
            .ok_or("literal peer release absent")?;
        same!(peer.capacity, 0);
        need!(peer.bytes.is_empty());
        // Peer remains in the caller's activation during actual helper
        // execution, with unchanged capacity, exact bytes and nominal role.
        for event in &actual.events {
            if let ComposedTypedEvent::Boundary(b) = event
                && b.activation != 0
            {
                let peer = b
                    .owners
                    .iter()
                    .find(|o| o.activation == 0 && o.id == 1)
                    .ok_or("suspended literal peer absent")?;
                same!(peer.stride, 4);
                let h = b
                    .live
                    .iter()
                    .find(|h| h.id == 1)
                    .ok_or("suspended peer map absent")?;
                same!(h.capacity, 0);
                need!(h.bytes.is_empty());
            }
        }
    }
    Ok(())
}
fn lower(source: &str) -> ir::SequenceModule {
    ir::lower_module(&rable_syntax::parse(source).unwrap()).unwrap()
}
fn schedules(k: usize) -> Vec<Vec<A>> {
    (0..(1usize << k))
        .map(|mask| {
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
        .collect()
}
fn compare_fixture(source: &str, k: usize, factory: bool, repeated: bool) {
    let module = lower(source);
    let verified = verify_sequence_module(&module).unwrap();
    assert!(prepare_native_sequence_layout(&verified).is_err());
    let graph = prepare_composed_byte_graph(&verified).unwrap();
    let plan = prepare_composed_typed_machine_layout(&graph).unwrap();
    assert_eq!(plan.max_growth_responses(), k);
    let fixture = prepare_fixture(&plan).unwrap();
    descriptor(&plan, fixture.frame_plan()).unwrap();
    let mut covered = vec![];
    for schedule in schedules(k) {
        let matched = compare_one(&plan, fixture.frame_plan(), &schedule, |a| {
            let actual = fixture.observe(a)?;
            literal_releases(&actual, a, factory, repeated)?;
            Ok(actual)
        })
        .unwrap();
        assert_eq!(
            matched.status,
            if schedule[0] == A::Denied { 17 } else { 173 }
        );
        let expected = if schedule[0] == A::Denied {
            1
        } else if repeated && schedule[1] == A::Denied {
            3
        } else {
            2
        };
        assert_eq!(matched.consumed, expected);
        if !covered.contains(&matched.proof) {
            covered.push(matched.proof);
        }
    }
    assert!(
        verified
            .observations()
            .iter()
            .all(|history| covered.contains(history))
    );
    // Short, genuinely completed denial is distinct from missing positive
    // replies. The latter must not call the ordinary comparator callback.
    let short = compare_one(&plan, fixture.frame_plan(), &[A::Denied], |a| {
        fixture.observe(a)
    })
    .unwrap();
    assert_eq!((short.status, short.consumed), (17, 1));
    for a in [&[][..], &[A::Available][..]] {
        let logical = a.iter().copied().map(response).collect::<Vec<_>>();
        let source = run_module(&module, &logical, ir::MAX_WORK as u64).unwrap();
        assert!(matches!(
            source.completion,
            ModuleCompletion::Incomplete(Incomplete::MissingReserveResponse)
        ));
        assert!(matches!(
            evaluate_composed_byte_graph(&graph, &logical).completion,
            ComposedByteCompletion::Stopped {
                error: rable_logic::SequenceByteError::MissingResponse,
                ..
            }
        ));
        assert!(
            compare_one(&plan, fixture.frame_plan(), a, |_| panic!(
                "incomplete source passed as ordinary observation"
            ))
            .is_err()
        );
        let err = fixture.observe(a).unwrap_err();
        let expected = "resource fixture allocation schedule exhausted (inconclusive)";
        assert!(
            err == expected
                || err
                    .strip_prefix(expected)
                    .and_then(|s| s.strip_prefix(" at 0x"))
                    .and_then(|s| s.strip_suffix(" (Syscall)"))
                    .is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_hexdigit())),
            "unexpected incomplete decoder rejection: {err}"
        );
    }
    let excess = vec![A::Available; k + 1];
    assert!(
        compare_one(&plan, fixture.frame_plan(), &excess, |_| panic!(
            "excess schedule passed"
        ))
        .is_err()
    );
    assert!(fixture.observe(&excess).is_err());
}
#[test]
fn exact_take_return_private_machine_matches_all_histories() {
    compare_fixture(TAKE, 2, false, false);
}
#[test]
fn exact_factory_take_private_machine_preserves_suspended_peer() {
    compare_fixture(FACTORY, 2, true, false);
}
fn repeated_source() -> String {
    TAKE.replace(
        "let observed:Sample=vec_at(&expanded,0);",
        "let repeated:Vec<Sample>=expand(expanded);let observed:Sample=vec_at(&repeated,0);",
    )
    .replace("vec_drop(expanded)", "vec_drop(repeated)")
}
#[test]
fn exact_repeated_take_private_machine_preserves_owner_across_activations() {
    compare_fixture(&repeated_source(), 3, false, true);
}
#[test]
fn private_composed_machine_rejects_mutated_source_roles_and_phase_descriptors() {
    let module = lower(FACTORY);
    let verified = verify_sequence_module(&module).unwrap();
    let graph = prepare_composed_byte_graph(&verified).unwrap();
    let plan = prepare_composed_typed_machine_layout(&graph).unwrap();
    let fixture = prepare_fixture(&plan).unwrap();
    let schedule = [A::Available; 2];
    let mut changed = fixture.frame_plan().clone();
    let f = changed
        .frames
        .iter_mut()
        .find(|f| f.function == plan.entry())
        .unwrap();
    f.markers.retain(|m| m.phase != ComposedTypedPhase::Resume);
    assert!(descriptor(&plan, &changed).is_err());
    assert!(
        model_closed_composed_typed_elf(&fixture.bytes, 5_000_000, &changed, &schedule).is_err()
    );
    let mut changed = fixture.frame_plan().clone();
    let f = changed
        .frames
        .iter_mut()
        .find(|f| f.function == plan.entry())
        .unwrap();
    let enter = f
        .markers
        .iter_mut()
        .find(|m| m.phase == ComposedTypedPhase::Enter)
        .unwrap();
    enter.value = 0;
    assert!(descriptor(&plan, &changed).is_err());
    assert!(
        model_closed_composed_typed_elf(&fixture.bytes, 5_000_000, &changed, &schedule).is_err()
    );
    let mut changed = fixture.frame_plan().clone();
    let f = changed
        .frames
        .iter_mut()
        .find(|f| f.function == plan.entry())
        .unwrap();
    f.owners[0].slot += 1;
    assert!(descriptor(&plan, &changed).is_err());
    assert!(
        model_closed_composed_typed_elf(&fixture.bytes, 5_000_000, &changed, &schedule).is_err()
    );
    // Actual decoded observation substitution must not pass even if the
    // completion status is unchanged. No fresh native/model authority.
    let actual = fixture.observe(&schedule).unwrap();
    let mut wrong = actual.clone();
    let b = wrong
        .events
        .iter_mut()
        .find_map(|e| match e {
            ComposedTypedEvent::Boundary(b) if b.activation > 0 && b.owners.len() > 1 => Some(b),
            _ => None,
        })
        .unwrap();
    b.owners[0].id += 1;
    assert!(compare_one(&plan, fixture.frame_plan(), &schedule, |_| Ok(wrong)).is_err());
    let mut wrong = actual;
    wrong.resource_events.pop();
    assert!(compare_one(&plan, fixture.frame_plan(), &schedule, |_| Ok(wrong)).is_err());
}

fn distinct_nominal_source() -> String {
    FACTORY.replace("struct Sample { valid:bool, reading:i16, code:u8 }","struct Sample { valid:bool, reading:i16, code:u8 }\nstruct Twin { valid:bool, reading:i16, code:u8 }")
        .replace("let peer:Vec<Sample>=vec_empty::<Sample>();","let peer:Vec<Twin>=vec_empty::<Twin>();")
}
#[test]
fn exact_distinct_nominal_peer_survives_same_width_owner_calls() {
    let source = distinct_nominal_source();
    let module = lower(&source);
    let ids = module
        .shapes
        .iter()
        .enumerate()
        .filter_map(|(i, ty)| match ty {
            Ty::Record { name, .. } if matches!(name.as_str(), "Sample" | "Twin") => Some(i),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(ids.len(), 2);
    assert_ne!(ids[0], ids[1]);
    assert_eq!(stride(&module, ids[0]).unwrap(), 4);
    assert_eq!(stride(&module, ids[1]).unwrap(), 4);
    compare_fixture(&source, 2, true, false);
}

#[path = "composed_typed_fixture_native.rs"]
mod native;
