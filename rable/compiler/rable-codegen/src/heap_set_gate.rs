//! Fixed private set model shell. These source fixtures exercise SetGraph
//! rather than MapPut. No compiler path, native linker or public authority.
use rable_logic::heap_map_proof::{
    SetCompletion, SetHistory, SetProofOutcome, SetProofResult, VerifiedHeapSet, verify_set,
};
use rable_mir::{
    heap_map_graph::{HeapMapTier, SetOperation},
    typed_map_scalar::Scalar,
};
use rable_semantics::{
    heap_map_reference::Event,
    resource_reference::ReserveResponse::{self, Available, Denied},
};

const COLLISION: &str = include_str!("heap_map_gate_fixtures/set_i16_bool_collision.rb");
const REFILL: &str = include_str!("heap_map_gate_fixtures/set_u8_u64_refill.rb");

// Only the two fixed source constants reach this private fixture shell.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum SetFixture {
    Collision,
    Refill,
}
impl SetFixture {
    fn source(self) -> &'static str {
        match self {
            Self::Collision => COLLISION,
            Self::Refill => REFILL,
        }
    }
    fn operations(self) -> usize {
        match self {
            Self::Collision => 18,
            Self::Refill => 16,
        }
    }
    fn missing_sites(self) -> [usize; 3] {
        match self {
            Self::Collision => [2, 3, 12],
            Self::Refill => [2, 3, 10],
        }
    }
    fn expected_return(self, responses: &[ReserveResponse]) -> Scalar {
        match self {
            Self::Collision => Scalar::U64(if responses[0] == Available { 1 } else { 2 }),
            Self::Refill => Scalar::Bool(responses[0] == Available),
        }
    }
}

fn prepare_fixed(kind: SetFixture) -> Result<VerifiedHeapSet, String> {
    let proof = verify_set(kind.source()).map_err(|e| format!("fixed set proof: {e:?}"))?;
    let graph = proof.graph();
    if graph.source() != kind.source()
        || graph.tier() != HeapMapTier::Slots8
        || graph.sites().len() != kind.operations()
        || graph.positive_reserve_sites() != 3
        || proof.histories().len() != 15
        || proof.references().len() != 15
    {
        return Err("fixed set source or history extent differs".into());
    }
    // Independently enumerate every response vector and fixed literal result.
    let schedules = (0..=3).flat_map(|len| {
        (0..(1usize << len)).map(move |mask| {
            (0..len)
                .map(|bit| {
                    if mask & (1 << bit) == 0 {
                        Available
                    } else {
                        Denied
                    }
                })
                .collect::<Vec<_>>()
        })
    });
    let mut complete = 0;
    for (h, expected) in proof.histories().iter().zip(schedules) {
        if h.responses != expected || h.consumed != expected.len() || h.unused != 0 {
            return Err("fixed set schedule differs".into());
        }
        match h.completion {
            SetCompletion::Returned(ret)
                if expected.len() == 3 && ret == kind.expected_return(&expected) =>
            {
                if h.steps.len() != kind.operations()
                    || !h.final_state.owners.is_empty()
                    || h.final_state.witnesses.len() != 2
                {
                    return Err("fixed set cleanup differs".into());
                }
                complete += 1;
            }
            SetCompletion::MissingResponse {
                site,
                owner,
                target,
            } if expected.len() < 3 && site == kind.missing_sites()[expected.len()] => {
                if site != h.steps.len()
                    || !matches!(graph.sites()[site].operation,SetOperation::Reserve {owner: actual_owner, target: actual_target, ..} if owner == actual_owner && target == actual_target)
                {
                    return Err("fixed set missing reserve differs".into());
                }
            }
            _ => return Err("fixed set result or response boundary differs".into()),
        }
        if h.steps.iter().any(|s| {
            s.before
                .owners
                .iter()
                .chain(&s.after.owners)
                .any(|o| o.slots.iter().any(|s| s.value.is_some()))
        }) {
            return Err("fixed set neutral lane differs".into());
        }
    }
    if complete != 8 {
        return Err("fixed set full history count differs".into());
    }
    Ok(proof)
}
fn normal(proof: &VerifiedHeapSet) -> &SetHistory {
    proof
        .histories()
        .iter()
        .find(|h| h.responses == [Available, Available, Available])
        .unwrap()
}
fn assert_read_only_duplicate(h: &SetHistory, site: usize, dest: usize) {
    let s = &h.steps[site];
    assert_eq!(
        s.outcome,
        SetProofOutcome::Result {
            dest,
            result: SetProofResult::InsertStatus(1)
        }
    );
    assert_eq!(s.before, s.after);
    assert!(!s.events.is_empty());
    assert!(
        s.events
            .iter()
            .all(|e| matches!(e, Event::Lane { write: false, .. }))
    );
}

#[test]
fn private_set_fixed_source_exact_proof_and_reference_histories_without_launch() {
    let p = prepare_fixed(SetFixture::Collision).unwrap();
    let h = normal(&p);
    assert_read_only_duplicate(h, 6, 4);
    assert_eq!(
        h.steps[7].outcome,
        SetProofOutcome::Result {
            dest: 5,
            result: SetProofResult::InsertStatus(2)
        }
    );
    assert_eq!(h.steps[7].before, h.steps[7].after);
    assert_eq!(
        h.steps[8].outcome,
        SetProofOutcome::Result {
            dest: 6,
            result: SetProofResult::ContainsPresent(false)
        }
    );
    assert_eq!(
        h.steps[9].outcome,
        SetProofOutcome::Result {
            dest: 7,
            result: SetProofResult::RemovePresent(true)
        }
    );
    assert_eq!(
        h.steps[10].outcome,
        SetProofOutcome::Result {
            dest: 8,
            result: SetProofResult::ContainsPresent(true)
        }
    );
    assert_eq!(h.steps[9].after.owners[0].slots[1].key, Scalar::I16(-1));
    assert!(!h.steps[9].after.owners[0].slots[1].occupied);
    assert_eq!(h.steps[12].before.owners[1], h.steps[12].after.owners[1]);
    let denied = p
        .histories()
        .iter()
        .find(|h| h.responses == [Available, Available, Denied])
        .unwrap();
    assert_eq!(denied.steps[12].before, denied.steps[12].after);

    let p = prepare_fixed(SetFixture::Refill).unwrap();
    let h = normal(&p);
    assert_read_only_duplicate(h, 6, 4);
    assert_eq!(
        h.steps[7].outcome,
        SetProofOutcome::Result {
            dest: 5,
            result: SetProofResult::RemovePresent(true)
        }
    );
    assert_eq!(
        h.steps[8].outcome,
        SetProofOutcome::Result {
            dest: 6,
            result: SetProofResult::ContainsPresent(false)
        }
    );
    assert_eq!(
        h.steps[9].outcome,
        SetProofOutcome::Result {
            dest: 7,
            result: SetProofResult::InsertStatus(0)
        }
    );
    assert_eq!(h.steps[10].before.owners[1], h.steps[10].after.owners[1]);
    assert_eq!(
        h.steps[12].outcome,
        SetProofOutcome::Result {
            dest: 9,
            result: SetProofResult::ContainsPresent(true)
        }
    );
}
