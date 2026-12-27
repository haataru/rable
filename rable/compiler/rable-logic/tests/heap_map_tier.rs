use rable_logic::heap_map_proof::{self, Completion, OperationResult, ProofError};
use rable_mir::heap_map_graph::{self, HeapMapTier, Operation};
use rable_semantics::resource_reference::ReserveResponse::{Available, Denied};

const WIDE: &str = r#"
#[verified]
fn main()->u64 effects [Alloc] ensures{result==0 || result==42}{
    let mut first:HashMap<u64,u64> = map_empty();
    let mut peer:HashMap<u64,u64> = map_empty();
    let base:MapReserveResult=map_try_reserve(&mut first,8);
    let insert:MapPutResult=map_put(&mut first,63,42);
    let collide:MapPutResult=map_put(&mut first,127,93);
    let peer_capacity:MapReserveResult=map_try_reserve(&mut peer,CAPACITY);
    let peer_put:MapPutResult=map_put(&mut peer,63,77);
    let grown:MapReserveResult=map_try_reserve(&mut first,CAPACITY);
    let removed:MapLookupResult=map_remove(&mut first,127);
    let found:MapLookupResult=map_get(&first,63);
    map_drop(first);
    map_drop(peer);
    return found.value;
}
"#;

fn source(cap: u64) -> String {
    WIDE.replace("CAPACITY", &cap.to_string())
}

#[test]
fn explicit_wide_tiers_prove_all_finite_histories_and_exact_slots() {
    for (tier, cap) in [(HeapMapTier::Slots16, 16), (HeapMapTier::Slots64, 64)] {
        let input = source(cap);
        let proof = heap_map_proof::verify_with_tier(&input, tier).unwrap();
        assert_eq!(proof.graph().source(), input);
        assert_eq!(proof.graph().tier(), tier);
        assert_eq!(tier.max_slots(), cap);
        assert_eq!(tier.peak_slots(), 3 * cap);
        assert_eq!(proof.graph().positive_reserve_sites(), 3);
        assert_eq!(proof.histories().len(), 15);
        for h in proof.histories() {
            if h.responses.len() == 3 {
                assert_eq!(
                    h.completion,
                    Completion::Returned(if h.responses[0] == Available { 42 } else { 0 })
                );
                assert_eq!(h.consumed, 3);
                let final_state = &h.steps.last().unwrap().after;
                assert!(final_state.owners.is_empty());
                assert_eq!(final_state.retired_owners, [0, 1]);
                assert_eq!(
                    final_state.retired_backings.len(),
                    h.responses.iter().filter(|&&r| r == Available).count()
                );
            } else {
                assert!(matches!(h.completion, Completion::MissingResponse { .. }));
                assert_eq!(h.consumed, h.responses.len());
            }
        }
        let normal = proof
            .histories()
            .iter()
            .find(|h| h.responses == [Available, Available, Available])
            .unwrap();
        let before = &normal.steps[6].after;
        let after = &normal.steps[7].after;
        // Rehash reads old occupied physical slot 0 (key127) before
        // physical slot7 (key63). Both collide at cap-1 under new modulus.
        assert_eq!(before.owners[0].slots[0].key, 127);
        assert_eq!(before.owners[0].slots[7].key, 63);
        assert_eq!(after.owners[0].identity, before.owners[0].identity);
        assert_ne!(after.owners[0].backing, before.owners[0].backing);
        assert_eq!(after.owners[1], before.owners[1]);
        assert_eq!(after.owners[0].slots.len(), cap as usize);
        assert_eq!(
            (
                after.owners[0].slots[0].tag,
                after.owners[0].slots[0].key,
                after.owners[0].slots[0].value
            ),
            (1, 63, 42)
        );
        assert_eq!(
            (
                after.owners[0].slots[cap as usize - 1].tag,
                after.owners[0].slots[cap as usize - 1].key,
                after.owners[0].slots[cap as usize - 1].value
            ),
            (1, 127, 93)
        );
        assert_eq!(after.owners[0].len, 2);
        let freed_slot = &normal.steps[8].after.owners[0].slots[cap as usize - 1];
        assert_eq!(
            (freed_slot.tag, freed_slot.key, freed_slot.value),
            (0, 127, 93)
        );
        assert_eq!(
            normal.steps[8].result,
            Some(OperationResult {
                status: 1,
                value: 93
            })
        );
        assert_eq!(
            normal.steps[9].result,
            Some(OperationResult {
                status: 1,
                value: 42
            })
        );
        let denied = proof
            .histories()
            .iter()
            .find(|h| h.responses == [Available, Available, Denied])
            .unwrap();
        assert_eq!(denied.steps[7].after, denied.steps[6].after);
        assert_eq!(
            denied.steps[7].result,
            Some(OperationResult {
                status: 2,
                value: 0
            })
        );
    }
}

#[test]
fn tier_selection_is_explicit_source_bound_and_rejects_widening() {
    use HeapMapTier::*;
    // The identical string and operation graph remain distinct sealed
    // values when explicit capacity tier differs. Consumers must bind tier,
    // not infer it from observed maximum capacity or source hash.
    let small = source(8);
    let legacy = heap_map_graph::lower_source(&small).unwrap();
    let explicit8 = heap_map_graph::lower_source_with_tier(&small, Slots8).unwrap();
    let explicit16 = heap_map_graph::lower_source_with_tier(&small, Slots16).unwrap();
    assert_eq!(legacy, explicit8);
    assert_eq!(legacy.sites(), explicit16.sites());
    assert_ne!(legacy, explicit16);
    assert_eq!(legacy.tier(), Slots8);
    assert_eq!(explicit16.tier(), Slots16);
    assert_eq!(
        heap_map_proof::verify(&small).unwrap().graph().tier(),
        Slots8
    );

    for cap in [16, 32, 64] {
        assert!(heap_map_graph::lower_source(&source(cap)).is_err());
        assert!(heap_map_proof::verify(&source(cap)).is_err());
        assert!(heap_map_graph::lower_source_with_tier(&source(cap), Slots64).is_ok());
    }
    for cap in [32, 64] {
        assert!(heap_map_graph::lower_source_with_tier(&source(cap), Slots16).is_err());
        assert!(heap_map_proof::verify_with_tier(&source(cap), Slots16).is_err());
    }
    for cap in [1, 17, 65, 257, u64::MAX] {
        let input = source(cap);
        for tier in [Slots8, Slots16, Slots64] {
            assert!(heap_map_graph::lower_source_with_tier(&input, tier).is_err());
            assert!(heap_map_proof::verify_with_tier(&input, tier).is_err());
        }
    }
    let overflow = WIDE.replace("CAPACITY", "18446744073709551616");
    assert!(heap_map_graph::lower_source_with_tier(&overflow, Slots64).is_err());
    assert!(heap_map_proof::verify_with_tier(&overflow, Slots64).is_err());
    let wrong = source(64).replace("result==0 || result==42", "result==0");
    assert!(matches!(
        heap_map_proof::verify_with_tier(&wrong, Slots64),
        Err(ProofError::Refuted { returned: 42, .. })
    ));
    let graph = heap_map_graph::lower_source_with_tier(&source(64), Slots64).unwrap();
    assert!(matches!(
        graph.sites()[7].operation,
        Operation::Reserve { target: 64, .. }
    ));
}
