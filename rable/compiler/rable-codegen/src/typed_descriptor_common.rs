//! Backend-neutral exact typed graph descriptor checks. The source layout and
//! independently captured observation catalog are checked without codegen or
//! linked/native execution authority.
use rable_logic::{ComposedMachineAbi, ComposedMachinePhase, PreparedComposedTypedMachineLayout};
use rable_mir::{
    Ty,
    owned_sequence::{self as ir, LocalKind},
};
use rable_semantics::{
    ComposedMutationFixturePlan, ComposedTypedAbi, ComposedTypedFixturePlan, ComposedTypedPhase,
    TypedGraphShape, TypedMutationMarkerOutcome as O, TypedSampleCopy, TypedSampleOwner,
};
use std::collections::BTreeSet;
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
pub(super) fn narrow(n: usize) -> Result<u16> {
    u16::try_from(n).map_err(|_| "numeric source role outside bound".into())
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
pub(super) fn shape_meta(ty: &Ty) -> Result<(usize, Vec<u16>)> {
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
pub(super) fn ty(module: &ir::SequenceModule, shape: usize) -> Result<&Ty> {
    module.shapes.get(shape).ok_or("source shape absent".into())
}
pub(super) fn stride(module: &ir::SequenceModule, shape: usize) -> Result<usize> {
    Ok(shape_meta(ty(module, shape)?)?.0)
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

pub(super) fn check_vector_descriptor(
    plan: &PreparedComposedTypedMachineLayout<'_>,
    descriptor: &ComposedTypedFixturePlan,
) -> Result<()> {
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
}
pub(crate) fn check_descriptor_mixed(
    plan: &rable_logic::PreparedComposedMutationMachineLayout<'_>,
    desc: &ComposedMutationFixturePlan,
) -> Result<()> {
    use crate::typed_mutation_common::{exit_descriptor, model_guard, model_primitive, model_site};
    let bodies = plan.graph().frames();
    descriptor_inner(
        DescriptorInputs {
            module: plan.graph().verified_module().module(),
            frames: plan.frames(),
            bodies,
            entry: plan.entry(),
            growth: plan.max_growth_responses(),
            events: plan.event_bound(),
            depth: plan.max_depth(),
            activations: plan.max_activations(),
        },
        &desc.composed,
    )?;
    let mut frames = BTreeSet::new();
    for frame in &desc.composed.frames {
        let id = usize::from(frame.function);
        let sites = plan.frames()[id]
            .mutations()
            .filter(|m| {
                plan.frames()[id]
                    .emission_order()
                    .contains(&usize::from(m.site.block))
            })
            .collect::<Vec<_>>();
        let mut found = desc
            .mutations
            .iter()
            .filter(|m| m.function == frame.function);
        if sites.is_empty() {
            need!(found.next().is_none());
            continue;
        }
        let actual = found
            .next()
            .ok_or("missing composed mutation captured sites")?;
        need!(found.next().is_none());
        need!(frames.insert(frame.function));
        same!(
            actual.exits,
            sites
                .iter()
                .map(|m| exit_descriptor(m.exit))
                .collect::<Vec<_>>()
        );
        let marks = sites
            .iter()
            .flat_map(|m| {
                m.some_marker
                    .map(|v| (model_site(m.exit.site()), O::Some, v))
                    .into_iter()
                    .chain([(model_site(m.exit.site()), O::None, m.none_marker)])
            })
            .collect::<Vec<_>>();
        same!(actual.markers.len(), marks.len());
        need!(marks.iter().all(|(site, outcome, value)| {
            actual
                .markers
                .iter()
                .filter(|m| m.site == *site && m.outcome == *outcome && m.value == *value)
                .count()
                == 1
        }));
        let calls = sites.iter().flat_map(|m| &m.calls).collect::<Vec<_>>();
        same!(actual.calls.len(), calls.len());
        need!(calls.iter().all(|c| {
            actual
                .calls
                .iter()
                .filter(|a| {
                    a.site == model_site(c.site)
                        && a.primitive == model_primitive(c.primitive)
                        && a.guard == model_guard(c.guard)
                        && a.owner == c.owner
                        && a.ordinal == c.ordinal
                        && a.lane == c.lane
                })
                .count()
                == 1
        }));
    }
    same!(frames.len(), desc.mutations.len());
    Ok(())
}
