//! Neutral exact legacy heap-map source/reference/catalog/decoded validators.
//! Extracted from the original finite model gate. No backend selection,
//! report, linkage, output or execution token. The production preparation
//! seam consumes the original classified proof once; explicit wider proof
//! preparation remains test-only.
use rable_logic::heap_map_proof::{self as proof, VerifiedHeapMap};
use rable_mir::heap_map_graph::{self as graph, Field, Graph, ReturnValue};
use rable_semantics::{
    dynamic_map_reference::Snapshot,
    heap_map_reference::{self as reference, Evaluation, Operation, Outcome},
    resource_reference::ReserveResponse::{self, Available, Denied},
};

#[derive(Debug)]
pub(super) struct GateHistory {
    pub(super) responses: Vec<ReserveResponse>,
    pub(super) expected: Evaluation,
    pub(super) returned: Option<u64>,
}

#[derive(Debug)]
pub(super) struct GateInputs {
    pub(super) verified: VerifiedHeapMap,
    pub(super) histories: Vec<GateHistory>,
}

pub(super) fn decoded_tier(tier: graph::HeapMapTier) -> rable_semantics::HeapMapTier {
    use graph::HeapMapTier as G;
    use rable_semantics::HeapMapTier as M;
    match tier {
        G::Slots8 => M::Slots8,
        G::Slots16 => M::Slots16,
        G::Slots64 => M::Slots64,
        G::Slots256 => M::Slots256,
        G::Slots4096 => M::Slots4096,
    }
}

pub(super) fn reference_operation(op: graph::Operation) -> Operation {
    use graph::Operation as G;
    match op {
        G::Empty { owner } => Operation::Empty { owner },
        G::Reserve { owner, target, .. } => Operation::Reserve { owner, target },
        G::Put {
            owner, key, value, ..
        } => Operation::Put { owner, key, value },
        G::Get { owner, key, .. } => Operation::Get { owner, key },
        G::Remove { owner, key, .. } => Operation::Remove { owner, key },
        G::Move { source, dest } => Operation::Move { source, dest },
        G::Drop { owner } => Operation::Drop { owner },
    }
}

fn result_destination(op: graph::Operation) -> Option<usize> {
    use graph::Operation as G;
    match op {
        G::Reserve { dest, .. }
        | G::Put { dest, .. }
        | G::Get { dest, .. }
        | G::Remove { dest, .. } => Some(dest),
        G::Empty { .. } | G::Move { .. } | G::Drop { .. } => None,
    }
}

fn compare_snapshot(expected: &proof::Snapshot, actual: &Snapshot) -> Result<(), String> {
    if expected.retired_owners != actual.retired_owners
        || expected.retired_backings != actual.retired_backings
        || expected.next_owner != actual.next_owner
        || expected.next_backing != actual.next_backing
        || !actual.loans.is_empty()
        || !actual.ended_loans.is_empty()
        || actual.next_loan != 0
        || expected.owners.len() != actual.owners.len()
    {
        return Err("heap map proof/reference identity frontier mismatch".into());
    }
    for (p, r) in expected.owners.iter().zip(&actual.owners) {
        if p.place != r.place
            || p.identity != r.identity
            || p.backing != r.backing
            || p.revision != r.revision
            || p.len != r.len
            || p.slots.len() != r.initialized.len()
            || p.slots.iter().zip(&r.initialized).any(|(a, b)| {
                a.tag != u64::from(b.occupied) || a.key != b.key || a.value != b.value
            })
        {
            return Err("heap map proof/reference owner/slot mismatch".into());
        }
    }
    Ok(())
}

/// Cross-check the independent proof and semantic Store before the emitter
/// or decoder is consulted. Reconstruct the reference return field from
/// actual reference results, never from the proof's terminal result.
pub(super) fn compare_pure(
    graph: &Graph,
    history: &proof::History,
    evaluation: &Evaluation,
) -> Result<Option<u64>, String> {
    if evaluation.tier() != decoded_tier(graph.tier())
        || history.steps.len() != evaluation.steps.len()
        || history.consumed != evaluation.allocations_consumed
        || history.responses.len().checked_sub(history.consumed)
            != Some(evaluation.unused_allocations)
    {
        return Err("heap map proof/reference history cardinality mismatch".into());
    }
    let mut previous = proof::Snapshot::default();
    let mut results = vec![None; graph.result_count()];
    for (index, (p, r)) in history.steps.iter().zip(&evaluation.steps).enumerate() {
        let source = graph.sites().get(index).ok_or("unexpected map site")?;
        if p.site != index || r.operation != reference_operation(source.operation) {
            return Err("heap map proof/reference source site mismatch".into());
        }
        compare_snapshot(&previous, &r.before)?;
        match (result_destination(source.operation), r.outcome, p.result) {
            (Some(dest), Outcome::Pair { status, value }, Some(pair))
                if (status, value) == (pair.status, pair.value) =>
            {
                let slot = results.get_mut(dest).ok_or("unknown map result")?;
                if slot.replace((status, value)).is_some() {
                    return Err("duplicate map result".into());
                }
            }
            (None, Outcome::Created { identity }, None)
                if matches!(source.operation, graph::Operation::Empty { .. })
                    && identity == previous.next_owner => {}
            (None, Outcome::Moved, None)
                if matches!(source.operation, graph::Operation::Move { .. }) => {}
            (None, Outcome::Dropped, None)
                if matches!(source.operation, graph::Operation::Drop { .. }) => {}
            _ => return Err("heap map proof/reference result mismatch".into()),
        }
        compare_snapshot(&p.after, &r.after)?;
        previous = p.after.clone();
    }
    match (history.completion, evaluation.completion) {
        (proof::Completion::Returned(value), reference::Completion::Finished) => {
            if evaluation.missing.is_some()
                || history.steps.len() != graph.sites().len()
                || results.iter().any(Option::is_none)
                || !previous.owners.is_empty()
            {
                return Err("incomplete heap map terminal state".into());
            }
            let terminal = match graph.return_value() {
                ReturnValue::Literal(value) => value,
                ReturnValue::Field { result, field } => {
                    let (status, value) = results
                        .get(result)
                        .copied()
                        .flatten()
                        .ok_or("missing reference return")?;
                    match field {
                        Field::Status => status,
                        Field::Value => value,
                    }
                }
            };
            if terminal != value || !graph.allowed_returns().contains(&terminal) {
                return Err("heap map independent return mismatch".into());
            }
            Ok(Some(terminal))
        }
        (
            proof::Completion::MissingResponse { site: p },
            reference::Completion::MissingResponse { site: r },
        ) if p == r && p == history.steps.len() && history.consumed == history.responses.len() => {
            let graph::Operation::Reserve { owner, target, .. } = graph
                .sites()
                .get(p)
                .ok_or("missing response at absent map site")?
                .operation
            else {
                return Err("missing response outside exact map reserve".into());
            };
            let current = previous
                .owners
                .iter()
                .find(|o| o.place == owner)
                .ok_or("missing response without live owner")?;
            if evaluation.missing != Some(reference::MissingBoundary { owner, target })
                || target <= current.slots.len() as u64
            {
                return Err("missing response at no-op map reserve".into());
            }
            Ok(None)
        }
        _ => Err("heap map proof/reference completion mismatch".into()),
    }
}

pub(super) fn schedules(k: usize) -> impl Iterator<Item = (usize, Vec<ReserveResponse>)> {
    (0..=k).flat_map(move |len| {
        (0..(1 << len)).map(move |mask| {
            let responses = (0..len)
                .rev()
                .map(|bit| {
                    if mask & (1 << bit) != 0 {
                        Available
                    } else {
                        Denied
                    }
                })
                .collect();
            (mask, responses)
        })
    })
}

fn prepare_extent(source: &str, verified: &VerifiedHeapMap) -> Result<(), String> {
    let graph = verified.graph();
    let k = graph.positive_reserve_sites();
    let tier = decoded_tier(graph.tier());
    if graph.source() != source
        || tier.max_slots() != graph.tier().max_slots()
        || graph.sites().len() > graph.tier().max_operations()
        || k > graph.tier().max_positive_reserve_sites()
        || verified.histories().len() != (1 << (k + 1)) - 1
    {
        return Err("heap map source proof coverage mismatch".into());
    }
    Ok(())
}

fn prepare_row(
    verified: &VerifiedHeapMap,
    operations: &[Operation],
    responses: Vec<ReserveResponse>,
) -> Result<GateHistory, String> {
    let graph = verified.graph();
    let k = graph.positive_reserve_sites();
    let tier = decoded_tier(graph.tier());
    if responses.len() > k {
        return Err("heap map response schedule exceeds source-derived bound".into());
    }
    let mut matches = verified
        .histories()
        .iter()
        .filter(|h| h.responses == responses);
    let h = matches.next().ok_or("missing map proof schedule")?;
    if matches.next().is_some() {
        return Err("duplicate map proof schedule".into());
    }
    let expected = reference::evaluate_tier(tier, operations, &responses)
        .map_err(|e| format!("map reference: {e:?}"))?;
    let returned = compare_pure(graph, h, &expected)?;
    if responses.len() == k && returned.is_none() {
        return Err("heap map full source schedule incomplete".into());
    }
    Ok(GateHistory {
        responses,
        expected,
        returned,
    })
}

fn prepare_verified(source: &str, verified: VerifiedHeapMap) -> Result<GateInputs, String> {
    prepare_extent(source, &verified)?;
    let graph = verified.graph();
    let operations: Vec<_> = graph
        .sites()
        .iter()
        .map(|s| reference_operation(s.operation))
        .collect();
    let mut histories = Vec::new();
    for (_, responses) in schedules(graph.positive_reserve_sites()) {
        histories.push(prepare_row(&verified, &operations, responses)?);
    }
    Ok(GateInputs {
        verified,
        histories,
    })
}

/// Independent reconstruction of just one original proof/reference row for
/// immutable model-data replay. No cached expected observation and no proof
/// reclassification. The caller retains the original exact proof identity.
#[cfg(feature = "own-o0-legacy-map-model")]
pub(super) fn prepare_replay_history(
    verified: &VerifiedHeapMap,
    responses: Vec<ReserveResponse>,
) -> Result<GateHistory, String> {
    let graph = verified.graph();
    prepare_extent(graph.source(), verified)?;
    let operations: Vec<_> = graph
        .sites()
        .iter()
        .map(|s| reference_operation(s.operation))
        .collect();
    prepare_row(verified, &operations, responses)
}

/// The machine observer read the actual full exit argument and every
/// operation/heap event; the independent footprint adapter binds the raw
/// runtime owner and mapping identities against the reference history.
pub(super) fn compare_machine_history(
    graph: &Graph,
    plan: &rable_semantics::HeapMapPlan,
    history: &GateHistory,
    actual: &rable_semantics::HeapMapModelRun,
) -> Result<(), String> {
    use rable_semantics::{HeapMapModelRun, heap_map_comparison::compare_machine_tier};
    let decoded_sites = match actual {
        HeapMapModelRun::Complete(actual) => &actual.operations,
        HeapMapModelRun::MissingResponse(actual) => &actual.operations,
    };
    for observation in decoded_sites {
        let descriptor = plan
            .sites
            .get(usize::try_from(observation.site).map_err(|_| "heap map site extent")?)
            .ok_or("decoded heap map site missing from catalog")?;
        if observation.offset != descriptor.offset {
            return Err("heap map decoded operation offset mismatch".into());
        }
    }
    compare_machine_tier(decoded_tier(graph.tier()), &history.expected, actual)
        .map_err(|why| format!("heap map decoded/reference comparison: {why:?}"))?;
    match (actual, history.expected.completion, history.returned) {
        (HeapMapModelRun::Complete(actual), reference::Completion::Finished, Some(returned)) => {
            if actual.allocations_consumed != history.expected.allocations_consumed
                || actual.unused_allocations != history.expected.unused_allocations
                || actual.elf.exit_arg != returned
                || u64::from(actual.elf.exit) != returned
                || actual.elf.instructions == 0
                || actual.operations.last().is_none_or(|step| {
                    !step.owners_after.is_empty()
                        || !step.table_after.is_empty()
                        || !step.after.is_empty()
                })
            {
                return Err("heap map decoded complete history/return/cleanup mismatch".into());
            }
        }
        (
            HeapMapModelRun::MissingResponse(actual),
            reference::Completion::MissingResponse { site },
            None,
        ) => {
            let graph::Operation::Reserve { owner, target, .. } = graph
                .sites()
                .get(site)
                .ok_or("heap map missing source reserve site")?
                .operation
            else {
                return Err("heap map decoded exhaustion outside source reserve".into());
            };
            let descriptor = plan.sites.get(site).ok_or("missing reserve descriptor")?;
            let prior = actual
                .operations
                .last()
                .ok_or("missing created owner before reserve")?;
            let owner_slot = u16::try_from(owner).map_err(|_| "heap map owner slot extent")?;
            let token = prior
                .owners_after
                .iter()
                .find_map(|&(slot, token)| (slot == owner_slot).then_some(token))
                .ok_or("decoded missing response without live source owner")?;
            if usize::try_from(actual.site).ok() != Some(site)
                || actual.offset != descriptor.offset
                || descriptor.owner != owner_slot
                || actual.operations.len() != site
                || actual.allocations_consumed != history.expected.allocations_consumed
                || actual.allocations_consumed != history.responses.len()
                || history.expected.unused_allocations != 0
                || actual.requested_bytes
                    != target
                        .checked_mul(graph::SLOT_BYTES)
                        .ok_or("heap map extent overflow")?
                || actual.args != [token, target, 0, 0]
                || actual.owners != prior.owners_after
                || actual.tables != prior.table_after
                || actual.mappings != prior.after
            {
                return Err("heap map decoded missing-response boundary mismatch".into());
            }
        }
        _ => return Err("heap map unexpected decoded completion".into()),
    }
    Ok(())
}

/// All caller metadata are sealed to the graph and checked independently
/// of the observer's own structural instruction/marker validation.
pub(super) fn compare_catalog(
    graph: &Graph,
    plan: &rable_semantics::HeapMapPlan,
) -> Result<(), String> {
    use graph::Operation as G;
    use rable_semantics::HeapMapOperation as M;
    let slot = |n: usize| u16::try_from(n).map_err(|_| "heap map slot overflow".to_owned());
    let owner_slots = (0..graph.owner_count())
        .map(slot)
        .collect::<Result<Vec<_>, _>>()?;
    if plan.owner_slots != owner_slots || plan.sites.len() != graph.sites().len() {
        return Err("heap map catalog source extent mismatch".into());
    }
    for (index, (source, actual)) in graph.sites().iter().zip(&plan.sites).enumerate() {
        let (kind, owner, moved, result) = match source.operation {
            G::Empty { owner } => (M::Create, owner, None, None),
            G::Reserve { owner, dest, .. } => (M::Reserve, owner, None, Some((dest, false))),
            G::Put { owner, dest, .. } => (M::Put, owner, None, Some((dest, true))),
            G::Get { owner, dest, .. } => (M::Get, owner, None, Some((dest, true))),
            G::Remove { owner, dest, .. } => (M::Remove, owner, None, Some((dest, true))),
            G::Move { source, dest } => (M::Move, source, Some(slot(dest)?), None),
            G::Drop { owner } => (M::Drop, owner, None, None),
        };
        let (status, value) = match result {
            Some((dest, pair)) => {
                let offset = graph
                    .owner_count()
                    .checked_add(dest.checked_mul(2).ok_or("map result extent overflow")?)
                    .ok_or("map result extent overflow")?;
                (
                    Some(slot(offset)?),
                    if pair { Some(slot(offset + 1)?) } else { None },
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
        {
            return Err(format!("heap map graph/catalog site {index} mismatch"));
        }
    }
    let marker = graph
        .owner_count()
        .checked_add(
            graph
                .result_count()
                .checked_mul(2)
                .ok_or("map frame extent overflow")?,
        )
        .ok_or("map frame extent overflow")?;
    if plan.marker_slot != slot(marker)? || plan.slot_words != slot(marker + 1)? {
        return Err("heap map graph/catalog frame extent mismatch".into());
    }
    Ok(())
}

pub(super) fn observe(
    graph: &Graph,
    image: &[u8],
    plan: &rable_semantics::HeapMapPlan,
    responses: &[ReserveResponse],
) -> Result<rable_semantics::HeapMapModelRun, String> {
    use rable_semantics::{ResourceFixtureAllocation as A, model_closed_heap_map_elf_tier_checked};
    if responses.len() > graph.positive_reserve_sites() {
        return Err("heap map response schedule exceeds source-derived bound".into());
    }
    let choices: Vec<_> = responses
        .iter()
        .map(|&r| match r {
            Available => A::Available,
            Denied => A::Denied,
        })
        .collect();
    model_closed_heap_map_elf_tier_checked(image, FUEL, plan, &choices, decoded_tier(graph.tier()))
}

fn different_decoded_tier(tier: graph::HeapMapTier) -> rable_semantics::HeapMapTier {
    decoded_tier(if tier == graph::HeapMapTier::Slots8 {
        graph::HeapMapTier::Slots16
    } else {
        graph::HeapMapTier::Slots8
    })
}

pub(super) fn check_altered_machine_history(
    graph: &Graph,
    plan: &rable_semantics::HeapMapPlan,
    history: &GateHistory,
    mut actual: rable_semantics::HeapMapModelRun,
) -> Result<(), String> {
    use rable_semantics::HeapMapModelRun as Run;
    let reject = |row: &Run| -> Result<(), String> {
        if compare_machine_history(graph, plan, history, row).is_ok() {
            return Err("heap map altered observation accepted".into());
        }
        Ok(())
    };
    match &mut actual {
        Run::Complete(o) => {
            o.elf.exit_arg ^= 256;
            reject(&actual)?;
            let Run::Complete(o) = &mut actual else {
                unreachable!()
            };
            o.elf.exit_arg ^= 256;
            o.operations[0].offset ^= 1;
            reject(&actual)?;
            let Run::Complete(o) = &mut actual else {
                unreachable!()
            };
            o.operations[0].offset ^= 1;
            let owner = o.operations[0].result[0];
            o.operations[0].result[0] = 0;
            reject(&actual)?;
            let Run::Complete(o) = &mut actual else {
                unreachable!()
            };
            o.operations[0].result[0] = owner;
            if let Some(i) = o.operations.iter().position(|op| !op.events.is_empty()) {
                let event = o.operations[i]
                    .events
                    .pop()
                    .ok_or("map missing last event")?;
                reject(&actual)?;
                let Run::Complete(o) = &mut actual else {
                    unreachable!()
                };
                o.operations[i].events.push(event);
            }
            let Run::Complete(o) = &mut actual else {
                unreachable!()
            };
            if let Some(i) = o.operations.iter().position(|op| !op.after.is_empty()) {
                o.operations[i].after[0].bytes[0] ^= 1;
                reject(&actual)?;
                let Run::Complete(o) = &mut actual else {
                    unreachable!()
                };
                o.operations[i].after[0].bytes[0] ^= 1;
            }
            let Run::Complete(o) = &mut actual else {
                unreachable!()
            };
            o.tier = different_decoded_tier(graph.tier());
            reject(&actual)?;
        }
        Run::MissingResponse(o) => {
            o.requested_bytes ^= 1;
            reject(&actual)?;
            let Run::MissingResponse(o) = &mut actual else {
                unreachable!()
            };
            o.requested_bytes ^= 1;
            let original_tier = o.tier;
            o.tier = different_decoded_tier(graph.tier());
            reject(&actual)?;
            let Run::MissingResponse(o) = &mut actual else {
                unreachable!()
            };
            o.tier = original_tier;
            o.offset ^= 1;
            reject(&actual)?;
            let Run::MissingResponse(o) = &mut actual else {
                unreachable!()
            };
            o.offset ^= 1;
            o.args[0] ^= 1;
            reject(&actual)?;
        }
    }
    Ok(())
}

/// Reconstruct instantaneous extents from observed allocate/release events,
/// including transient simultaneous old and new backing during rehash.
/// Exact event/address/byte identity is independently verified by the usual
/// comparator before this separate literal capacity/peak check.
pub(super) fn sparse4096_machine_extent(
    ops: &[rable_semantics::HeapMapOperationObservation],
) -> Result<(u64, usize), String> {
    use rable_semantics::HeapMapEvent;
    use std::collections::BTreeMap;
    let mut live = BTreeMap::new();
    let mut peak = 0u64;
    let mut total_events = 0usize;
    for op in ops {
        let map_extents = |maps: &[rable_semantics::HeapMapMapping]| -> Result<_, String> {
            if maps.len() > 2 {
                return Err("sparse map count exceeded".into());
            }
            let mut extents = BTreeMap::new();
            for map in maps {
                let bytes = u64::try_from(map.bytes.len()).map_err(|e| e.to_string())?;
                if bytes > 98_304
                    || bytes == 0
                    || !bytes.is_multiple_of(24)
                    || extents.insert(map.base, bytes).is_some()
                {
                    return Err("sparse map initialized extent differs".into());
                }
            }
            Ok(extents)
        };
        if live != map_extents(&op.before)? || op.events.len() > 131_072 {
            return Err("sparse map before/operation extent differs".into());
        }
        total_events = total_events
            .checked_add(op.events.len())
            .ok_or("sparse event count overflow")?;
        for event in &op.events {
            match event {
                HeapMapEvent::Allocate { bytes, base } => {
                    if *bytes > 98_304 || *bytes == 0 || !bytes.is_multiple_of(24) {
                        return Err("sparse requested extent differs".into());
                    }
                    if let Some(base) = base {
                        if live.insert(*base, *bytes).is_some() || live.len() > 2 {
                            return Err("sparse live/proposed map count or identity differs".into());
                        }
                        let extent = live
                            .values()
                            .copied()
                            .try_fold(0u64, u64::checked_add)
                            .ok_or("sparse map peak overflow")?;
                        if extent > 196_608 {
                            return Err("sparse map peak extent exceeded".into());
                        }
                        peak = peak.max(extent);
                    }
                }
                HeapMapEvent::Release { base, bytes } => {
                    if live.remove(base) != Some(*bytes) {
                        return Err("sparse map release extent differs".into());
                    }
                }
                HeapMapEvent::Access { .. } => {}
            }
        }
        if live != map_extents(&op.after)? {
            return Err("sparse map after extent differs".into());
        }
    }
    if total_events > 1_048_576 {
        return Err("sparse map aggregate event extent exceeded".into());
    }
    Ok((peak, total_events))
}

pub(super) const FUEL: u64 = 1_000_000;

pub(super) fn classify_source(source: &str) -> Result<proof::ClassifiedMapProof, String> {
    proof::verify_classified(source).map_err(|e| format!("map proof: {e:?}"))
}

pub(super) fn prepare_classified_legacy(
    source: &str,
    classified: proof::ClassifiedMapProof,
) -> Result<GateInputs, String> {
    let verified = classified
        .into_legacy()
        .ok_or("map proof missing legacy graph")?;
    prepare_verified(source, verified)
}

#[cfg(test)]
pub(super) fn prepare_explicit_fixture(
    source: &str,
    verified: VerifiedHeapMap,
) -> Result<GateInputs, String> {
    prepare_verified(source, verified)
}

pub(super) fn compare_observed_extent(
    graph: &Graph,
    actual: &rable_semantics::HeapMapModelRun,
) -> Result<(), String> {
    use rable_semantics::HeapMapModelRun;
    let tier = decoded_tier(graph.tier());
    let (ops, actual_tier) = match actual {
        HeapMapModelRun::Complete(o) => (&o.operations, o.tier),
        HeapMapModelRun::MissingResponse(o) => (&o.operations, o.tier),
    };
    // Same exposed event/extent bound as the private wide gate.
    // Slots8 keeps its prior per-operation bound; no new
    // aggregate bound is imposed on the old narrow path.
    if actual_tier != tier
        || tier
            .max_total_events()
            .is_some_and(|max| ops.iter().map(|o| o.events.len()).sum::<usize>() > max)
        || ops.iter().any(|op| {
            op.events.len() > tier.max_operation_events()
                || [&op.before, &op.after].into_iter().any(|maps| {
                    maps.len() > 2
                        || maps
                            .iter()
                            .any(|m| m.bytes.len() as u64 > tier.max_mapping_bytes())
                })
        })
    {
        return Err("heap map observed tier/event or mapping extent differs".into());
    }
    if graph.tier() == graph::HeapMapTier::Slots4096 {
        // Include simultaneous old/new mappings during a rehash,
        // not only the before/after owner snapshots.
        sparse4096_machine_extent(ops)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use graph::HeapMapTier::{Slots8, Slots16, Slots64, Slots256, Slots4096};

    #[test]
    fn exact_original_classified_legacy_all_five_tiers_and_schedule_order_no_emission() {
        for (source, tier) in [
            (
                include_str!("../tests/fixtures/public_heap_map_collision.rb"),
                Slots8,
            ),
            (
                include_str!("../tests/fixtures/public_heap_map_16.rb"),
                Slots16,
            ),
            (
                include_str!("../tests/fixtures/public_heap_map_64.rb"),
                Slots64,
            ),
            (
                include_str!("../tests/fixtures/public_heap_map_256.rb"),
                Slots256,
            ),
            (
                include_str!("../tests/fixtures/public_heap_map_4096.rb"),
                Slots4096,
            ),
        ] {
            let classified = classify_source(source).unwrap();
            assert!(classified.typed().is_none());
            let exact = prepare_classified_legacy(source, classified).unwrap();
            let graph = exact.verified.graph();
            assert_eq!(graph.source(), source);
            assert_eq!(graph.tier(), tier);
            let k = graph.positive_reserve_sites();
            assert_eq!(exact.histories.len(), (1usize << (k + 1)) - 1);
            let mut full = 0;
            let mut prefix = 0;
            for ((_, responses), row) in schedules(k).zip(&exact.histories) {
                assert_eq!(row.responses, responses);
                let proof = exact
                    .verified
                    .histories()
                    .iter()
                    .find(|h| h.responses == responses)
                    .unwrap();
                assert_eq!(
                    compare_pure(graph, proof, &row.expected).unwrap(),
                    row.returned
                );
                if responses.len() == k {
                    assert!(row.returned.is_some());
                    full += 1;
                } else {
                    prefix += 1;
                }
            }
            assert_eq!((full, prefix), (1usize << k, (1usize << k) - 1));
        }
    }

    #[test]
    fn exact_original_classifier_disjoint_typed_and_detached_source_no_retry_no_emission() {
        let typed = include_str!("../tests/fixtures/public_typed_heap_map_status.rb");
        let classified = classify_source(typed).unwrap();
        assert!(classified.typed().is_some());
        assert_eq!(
            prepare_classified_legacy(typed, classified).unwrap_err(),
            "map proof missing legacy graph"
        );
        let source = include_str!("../tests/fixtures/public_heap_map_collision.rb");
        let detached = format!("{source}\n");
        let classified = classify_source(source).unwrap();
        assert_eq!(
            prepare_classified_legacy(&detached, classified).unwrap_err(),
            "heap map source proof coverage mismatch"
        );
        assert!(classify_source("@").is_err());
    }
}
