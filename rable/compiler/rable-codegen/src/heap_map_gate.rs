//! Independent fixed-source admission composition for the first heap map.
//! No public compilation route and no execution of generated host images.
use rable_logic::heap_map_proof::{self as proof, VerifiedHeapMap};
use rable_mir::heap_map_graph::{self as graph, Field, Graph, ReturnValue};
use rable_semantics::{
    dynamic_map_reference::Snapshot,
    heap_map_reference::{self as reference, Evaluation, Operation, Outcome},
    resource_reference::ReserveResponse::{self, Available, Denied},
};

#[derive(Clone, Copy)]
struct Fixture {
    name: &'static str,
    source: &'static str,
    k: usize,
    /// Complete schedules in lexicographic order (D=0, A=1).
    complete_returns: &'static [u64],
}

const FIXTURES: [Fixture; 3] = [
    Fixture {
        name: "collision_rehash",
        source: include_str!("heap_map_gate_fixtures/collision_rehash.rb"),
        k: 3,
        complete_returns: &[0, 0, 0, 0, 93, 93, 93, 93],
    },
    Fixture {
        name: "peer_move",
        source: include_str!("heap_map_gate_fixtures/peer_move.rb"),
        k: 3,
        complete_returns: &[0, 0, 41, 41, 0, 0, 41, 41],
    },
    Fixture {
        name: "zero_and_noop",
        source: include_str!("heap_map_gate_fixtures/zero_and_noop.rb"),
        k: 2,
        complete_returns: &[0, 0, 0, 0],
    },
];

#[derive(Debug)]
struct GateHistory {
    responses: Vec<ReserveResponse>,
    expected: Evaluation,
    returned: Option<u64>,
}

#[derive(Debug)]
struct GateInputs {
    verified: VerifiedHeapMap,
    histories: Vec<GateHistory>,
}

fn reference_operation(op: graph::Operation) -> Operation {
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
fn compare_pure(
    graph: &Graph,
    history: &proof::History,
    evaluation: &Evaluation,
) -> Result<Option<u64>, String> {
    if history.steps.len() != evaluation.steps.len()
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
            if history.steps.len() != graph.sites().len()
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
            if target <= current.slots.len() as u64 {
                return Err("missing response at no-op map reserve".into());
            }
            Ok(None)
        }
        _ => Err("heap map proof/reference completion mismatch".into()),
    }
}

fn schedules(k: usize) -> impl Iterator<Item = (usize, Vec<ReserveResponse>)> {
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

fn prepare_pure(fixture: Fixture) -> Result<GateInputs, String> {
    let verified = proof::verify(fixture.source).map_err(|e| format!("map proof: {e:?}"))?;
    let graph = verified.graph();
    if graph.source() != fixture.source
        || graph.positive_reserve_sites() != fixture.k
        || fixture.complete_returns.len() != 1 << fixture.k
        || verified.histories().len() != (1 << (fixture.k + 1)) - 1
    {
        return Err("heap map fixed-source proof coverage mismatch".into());
    }
    let operations: Vec<_> = graph
        .sites()
        .iter()
        .map(|s| reference_operation(s.operation))
        .collect();
    let mut histories = Vec::new();
    for (mask, responses) in schedules(fixture.k) {
        let mut matches = verified
            .histories()
            .iter()
            .filter(|h| h.responses == responses);
        let h = matches.next().ok_or("missing map proof schedule")?;
        if matches.next().is_some() {
            return Err("duplicate map proof schedule".into());
        }
        let expected = reference::evaluate(&operations, &responses)
            .map_err(|e| format!("map reference: {e:?}"))?;
        let returned = compare_pure(graph, h, &expected)?;
        if responses.len() == fixture.k {
            if returned != Some(fixture.complete_returns[mask]) {
                return Err(format!(
                    "{} literal full history mismatch: {responses:?}",
                    fixture.name
                ));
            }
        } else {
            let expected_short = if fixture.name == "zero_and_noop" && responses == [Available] {
                Some(0)
            } else {
                None
            };
            if returned != expected_short {
                return Err(format!(
                    "{} literal short history mismatch: {responses:?}",
                    fixture.name
                ));
            }
        }
        let consumed = if fixture.name == "zero_and_noop" && responses.first() == Some(&Available) {
            1
        } else {
            responses.len()
        };
        if expected.allocations_consumed != consumed {
            return Err("literal fixture response consumption mismatch".into());
        }
        histories.push(GateHistory {
            responses,
            expected,
            returned,
        });
    }
    Ok(GateInputs {
        verified,
        histories,
    })
}

#[test]
fn fixed_heap_map_all_proof_and_independent_reference_histories_agree() {
    let mut count = 0;
    for fixture in FIXTURES {
        let gate = prepare_pure(fixture).unwrap_or_else(|e| panic!("{}: {e}", fixture.name));
        assert_eq!(gate.verified.graph().source(), fixture.source);
        for history in gate.histories {
            assert_eq!(
                history.expected.allocations_consumed + history.expected.unused_allocations,
                history.responses.len()
            );
            assert_eq!(
                history.returned.is_some(),
                history.expected.completion == reference::Completion::Finished
            );
            count += 1;
        }
    }
    assert_eq!(count, 37);
}

#[test]
fn fixed_heap_map_rejects_bad_contract_capacity_and_ownership_before_emission() {
    let source = FIXTURES[0].source;
    let false_contract = source.replace("result==0 || result==93", "result==0");
    assert!(matches!(
        proof::verify(&false_contract),
        Err(proof::ProofError::Refuted { .. })
    ));
    for changed in [
        source.replace("map_try_reserve(&mut m,2)", "map_try_reserve(&mut m,3)"),
        source.replace("map_drop(moved);", ""),
        source.replace("map_get(&moved,3)", "map_get(&m,3)"),
        source.replace("map_drop(moved);", "map_drop(moved); map_drop(moved);"),
        source.replace("HashMap<u64,u64>", "HashMap<u64,u16>"),
        source.replace("map_get(&m,0)", "map_unknown(&m,0)"),
    ] {
        assert!(matches!(
            proof::verify(&changed),
            Err(proof::ProofError::Projection(_))
        ));
    }
}
