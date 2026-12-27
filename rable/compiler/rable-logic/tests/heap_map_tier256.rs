use rable_logic::heap_map_proof::{self, Completion, OperationResult, ProofError};
use rable_mir::heap_map_graph::{self as graph, HeapMapTier};
use rable_semantics::resource_reference::ReserveResponse::{Available, Denied};

const SOURCE: &str = r#"
#[verified]
fn main()->u64 effects [Alloc] ensures{result==0 || result==115}{
    let mut m:HashMap<u64,u64> = map_empty();
    let mut peer:HashMap<u64,u64> = map_empty();
    let base:MapReserveResult=map_try_reserve(&mut m,128);
    let insert:MapPutResult=map_put(&mut m,255,115);
    let collide:MapPutResult=map_put(&mut m,511,79);
    let other:MapReserveResult=map_try_reserve(&mut peer,256);
    let peer_insert:MapPutResult=map_put(&mut peer,255,77);
    let grown:MapReserveResult=map_try_reserve(&mut m,256);
    let remains:MapReserveResult=map_try_reserve(&mut m,0);
    let deleted:MapLookupResult=map_remove(&mut m,511);
    let captured:MapLookupResult=map_get(&m,255);
    let mut moved:HashMap<u64,u64> = peer;
    map_drop(m);
    let peer_after:MapLookupResult=map_get(&moved,255);
    map_drop(moved);
    return captured.value;
}
"#;

#[test]
fn explicit_slots256_proves_every_history_and_exact_wide_rehash() {
    use HeapMapTier::Slots256;
    assert_eq!(Slots256.max_slots(), 256);
    assert_eq!(Slots256.peak_slots(), 768);
    assert_eq!(Slots256.max_mapping_bytes(), 6144);
    assert_eq!(Slots256.peak_bytes(), 18432);
    let verified = heap_map_proof::verify_with_tier(SOURCE, Slots256).unwrap();
    assert_eq!(verified.graph().tier(), Slots256);
    assert_eq!(verified.graph().source(), SOURCE);
    assert_eq!(verified.graph().positive_reserve_sites(), 3);
    assert_eq!(verified.histories().len(), 15);
    for history in verified.histories() {
        if history.responses.len() == 3 {
            assert_eq!(
                history.completion,
                Completion::Returned(if history.responses[0] == Available {
                    115
                } else {
                    0
                })
            );
            assert_eq!(history.consumed, 3);
            let final_state = &history.steps.last().unwrap().after;
            assert!(final_state.owners.is_empty());
            assert_eq!(final_state.retired_owners, [0, 1]);
            assert_eq!(
                final_state.retired_backings.len(),
                history
                    .responses
                    .iter()
                    .filter(|&&r| r == Available)
                    .count()
            );
            assert_eq!(
                history.steps[8].result,
                Some(OperationResult {
                    status: 0,
                    value: 0
                })
            );
            assert_eq!(history.steps[8].after, history.steps[7].after);
        } else {
            assert!(matches!(
                history.completion,
                Completion::MissingResponse { .. }
            ));
            assert_eq!(history.consumed, history.responses.len());
        }
    }

    let all = verified
        .histories()
        .iter()
        .find(|h| h.responses == [Available, Available, Available])
        .unwrap();
    let before = &all.steps[6].after;
    let after = &all.steps[7].after;
    // Exact collision wrap, ordered reinsertion into new modulo, and old
    // table kept live alongside independent peer + temporary growth. The
    // logical peak is 128+256+256 slots, not just the committed new table.
    assert_eq!(before.owners[0].slots.len(), 128);
    assert_eq!(
        (
            before.owners[0].slots[127].key,
            before.owners[0].slots[0].key
        ),
        (255, 511)
    );
    assert_eq!(before.owners[1].slots.len(), 256);
    assert_eq!(after.owners[0].slots.len(), 256);
    assert_eq!(after.owners[0].identity, before.owners[0].identity);
    assert_ne!(after.owners[0].backing, before.owners[0].backing);
    assert_eq!(after.owners[1], before.owners[1]);
    assert_eq!(
        (
            after.owners[0].slots[255].tag,
            after.owners[0].slots[255].key,
            after.owners[0].slots[255].value
        ),
        (1, 511, 79)
    );
    assert_eq!(
        (
            after.owners[0].slots[0].tag,
            after.owners[0].slots[0].key,
            after.owners[0].slots[0].value
        ),
        (1, 255, 115)
    );
    assert_eq!(after.owners[0].len, 2);
    assert_eq!(after.retired_backings, [0]);
    assert_eq!(
        all.steps[9].result,
        Some(OperationResult {
            status: 1,
            value: 79
        })
    );
    let vacancy = all.steps[9].after.owners[0].slots[255];
    assert_eq!((vacancy.tag, vacancy.key, vacancy.value), (0, 511, 79));
    assert_eq!(
        all.steps[10].result,
        Some(OperationResult {
            status: 1,
            value: 115
        })
    );
    assert_eq!(
        all.steps[13].result,
        Some(OperationResult {
            status: 1,
            value: 77
        })
    );
    let denied = verified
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

#[test]
fn slots256_selection_and_explicit_proof_reject_bad_capacities_and_contracts() {
    use HeapMapTier::*;
    assert!(graph::lower_source(SOURCE).is_err());
    let selected = heap_map_proof::verify_minimum_tier(SOURCE).unwrap();
    let explicit = heap_map_proof::verify_with_tier(SOURCE, Slots256).unwrap();
    assert_eq!(selected.graph(), explicit.graph());
    assert_eq!(selected.histories(), explicit.histories());
    for tier in [Slots8, Slots16, Slots64] {
        assert!(graph::lower_source_with_tier(SOURCE, tier).is_err());
        assert!(heap_map_proof::verify_with_tier(SOURCE, tier).is_err());
    }
    let narrow = SOURCE.replace(",128)", ",16)").replace(",256)", ",64)");
    let selected = heap_map_proof::verify_minimum_tier(&narrow).unwrap();
    let wider = heap_map_proof::verify_with_tier(&narrow, Slots256).unwrap();
    assert_eq!(selected.graph().tier(), Slots64);
    assert_eq!(selected.graph().source(), wider.graph().source());
    assert_eq!(selected.graph().sites(), wider.graph().sites());
    assert_eq!(selected.histories(), wider.histories());
    assert_ne!(selected.graph(), wider.graph());
    for cap in [1, 3, 129, 255, 257, 512, u64::MAX] {
        let changed = SOURCE.replace(",128)", &format!(",{cap})"));
        assert!(graph::lower_source_with_tier(&changed, Slots256).is_err());
        assert!(heap_map_proof::verify_with_tier(&changed, Slots256).is_err());
    }
    let overflow = SOURCE.replace(",128)", ",18446744073709551616)");
    assert!(graph::lower_source_with_tier(&overflow, Slots256).is_err());
    let fourth = SOURCE.replace(
        "map_drop(m);",
        "let again:MapReserveResult=map_try_reserve(&mut m,256); map_drop(m);",
    );
    assert!(graph::lower_source_with_tier(&fourth, Slots256).is_err());
    let unsupported = SOURCE.replace("HashMap<u64,u64>", "HashMap<u64,u8>");
    assert!(heap_map_proof::verify_with_tier(&unsupported, Slots256).is_err());
    let failed = SOURCE.replace("result==0 || result==115", "result==0");
    assert!(matches!(
        heap_map_proof::verify_with_tier(&failed, Slots256),
        Err(ProofError::Refuted { returned: 115, .. })
    ));
}
