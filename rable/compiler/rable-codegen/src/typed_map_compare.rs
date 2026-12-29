//! Backend-neutral typed associative source/decoded comparison. Both
//! legacy and own caller routes use these exact independently derived
//! source site, raw table and complete/incomplete response checks.
use rable_logic::heap_map_proof::{TypedCompletion, TypedHistory};
use rable_mir::heap_map_graph::{self as graph, Operation, TypedGraph};
use rable_semantics::{
    HeapMapModelRun, HeapMapOperation as M, HeapMapPlan, HeapMapTier,
    typed_heap_map_bridge::{TypedEvaluation, compare_typed_machine},
    typed_heap_map_observation::check_canonical_observation,
};

pub(crate) const FUEL: u64 = 1_000_000;

fn slot(n: usize) -> Result<u16, String> {
    u16::try_from(n).map_err(|_| "typed map frame slot extent".into())
}

/// Reconstruct independently from the sealed source, not the emitter's
/// describe/slot helpers or a caller-provided type/role catalog.
pub(crate) fn compare_plan(graph: &TypedGraph, plan: &HeapMapPlan) -> Result<(), String> {
    let count = graph.owner_types().len();
    let marker = count
        .checked_add(
            graph
                .result_types()
                .len()
                .checked_mul(2)
                .ok_or("typed result extent")?,
        )
        .ok_or("typed marker extent")?;
    if plan.owner_slots != (0..count).map(slot).collect::<Result<Vec<_>, _>>()?
        || plan.sites.len() != graph.sites().len()
        || plan.marker_slot != slot(marker)?
        || plan.slot_words != slot(marker + 1)?
        || plan.frame_size > 4096
        || !plan.frame_size.is_multiple_of(16)
        || !plan.slot_offset.is_multiple_of(8)
        || plan
            .slot_offset
            .checked_add(u32::from(plan.slot_words) * 8)
            .is_none_or(|end| end > plan.frame_size)
    {
        return Err("typed map source/plan geometry mismatch".into());
    }
    for (index, (src, actual)) in graph.sites().iter().zip(&plan.sites).enumerate() {
        let (kind, owner, moved, result) = match src.operation {
            Operation::Empty { owner } => (M::Create, owner, None, None),
            Operation::Reserve { owner, dest, .. } => {
                (M::Reserve, owner, None, Some((dest, false)))
            }
            Operation::Put { owner, dest, .. } => (M::Put, owner, None, Some((dest, true))),
            Operation::Get { owner, dest, .. } => (M::Get, owner, None, Some((dest, true))),
            Operation::Remove { owner, dest, .. } => (M::Remove, owner, None, Some((dest, true))),
            Operation::Move { source, dest } => (M::Move, source, Some(slot(dest)?), None),
            Operation::Drop { owner } => (M::Drop, owner, None, None),
        };
        let (status, value) = match result {
            Some((dest, pair)) => {
                let idx = count
                    .checked_add(dest.checked_mul(2).ok_or("typed result extent")?)
                    .ok_or("typed result extent")?;
                (
                    Some(slot(idx)?),
                    if pair { Some(slot(idx + 1)?) } else { None },
                )
            }
            None => (None, None),
        };
        if actual.operation != kind
            || actual.owner != slot(owner)?
            || actual.dest != moved
            || actual.status != status
            || actual.value != value
            || actual.marker.value != slot(index + 1)?
            || actual.offset >= actual.marker.start
            || actual.marker.start >= actual.marker.end
            || index
                .checked_sub(1)
                .is_some_and(|p| plan.sites[p].marker.end > actual.offset)
        {
            return Err(format!("typed map source/plan site {index} mismatch"));
        }
    }
    Ok(())
}

pub(crate) fn compare_decoded(
    graph: &TypedGraph,
    plan: &HeapMapPlan,
    h: &TypedHistory,
    reference: &TypedEvaluation,
    actual: &HeapMapModelRun,
) -> Result<(), String> {
    compare_plan(graph, plan)?;
    check_canonical_observation(graph.owner_types(), graph.return_kind(), plan, actual)
        .map_err(|e| format!("typed canonical observer: {e:?}"))?;
    compare_typed_machine(reference, actual).map_err(|e| format!("typed raw footprint: {e:?}"))?;
    match (h.completion, actual) {
        (TypedCompletion::Returned(ret), HeapMapModelRun::Complete(actual)) => {
            let returned = graph
                .return_kind()
                .encode(ret)
                .map_err(|e| format!("typed return: {e:?}"))?;
            if actual.tier != HeapMapTier::Slots8
                || returned > 255
                || actual.elf.exit_arg != returned
                || u64::from(actual.elf.exit) != returned
                || actual.elf.instructions == 0
                || actual.operations.len() != h.steps.len()
                || actual.allocations_consumed != h.consumed
                || actual.unused_allocations != h.unused
                || actual.operations.last().is_none_or(|s| {
                    !s.owners_after.is_empty() || !s.table_after.is_empty() || !s.after.is_empty()
                })
            {
                return Err("typed decoded complete history/return/cleanup mismatch".into());
            }
        }
        (
            TypedCompletion::MissingResponse {
                site,
                owner,
                target,
            },
            HeapMapModelRun::MissingResponse(actual),
        ) => {
            let descriptor = plan
                .sites
                .get(site)
                .ok_or("typed missing reserve descriptor")?;
            let prior = actual
                .operations
                .last()
                .ok_or("typed missing reserve prior owner")?;
            let owner = slot(owner)?;
            let token = prior
                .owners_after
                .iter()
                .find_map(|&(r, t)| (r == owner).then_some(t))
                .ok_or("typed missing owner token")?;
            if actual.tier != HeapMapTier::Slots8
                || actual.site as usize != site
                || actual.offset != descriptor.offset
                || descriptor.owner != owner
                || actual.operations.len() != h.steps.len()
                || actual.operations.len() != site
                || actual.allocations_consumed != h.consumed
                || h.consumed != h.responses.len()
                || h.unused != 0
                || actual.requested_bytes
                    != target
                        .checked_mul(graph::SLOT_BYTES)
                        .ok_or("typed extent overflow")?
                || actual.args != [token, target, 0, 0]
                || actual.owners != prior.owners_after
                || actual.tables != prior.table_after
                || actual.mappings != prior.after
            {
                return Err("typed decoded missing response mismatch".into());
            }
        }
        _ => return Err("typed decoded unexpected completion".into()),
    }
    Ok(())
}
