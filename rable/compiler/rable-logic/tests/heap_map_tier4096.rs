use rable_logic::heap_map_proof::{self, Completion, OperationResult, ProofError, Slot};
use rable_mir::heap_map_graph::{self as graph, HeapMapTier};
use rable_semantics::resource_reference::ReserveResponse::{Available, Denied};

const REHASH: &str =
    include_str!("../../rable-codegen/src/heap_map_gate_fixtures/wide_rehash4096.rb");
const PEER: &str = include_str!("../../rable-codegen/src/heap_map_gate_fixtures/wide_peer4096.rb");
const ORDINARY: &str =
    include_str!("../../rable-codegen/src/heap_map_gate_fixtures/wide_ordinary4096.rb");

fn slot(key: u64, value: u64) -> Slot {
    Slot { tag: 1, key, value }
}

fn pair(status: u64, value: u64) -> Option<OperationResult> {
    Some(OperationResult { status, value })
}

#[test]
fn slots4096_private_limits_and_every_literal_history() {
    use HeapMapTier::*;
    assert_eq!(Slots4096.max_slots(), 4096);
    assert_eq!(Slots4096.max_mapping_bytes(), 98_304);
    assert_eq!(Slots4096.peak_mappings(), 2);
    assert_eq!(Slots4096.peak_slots(), 8192);
    assert_eq!(Slots4096.peak_bytes(), 196_608);
    assert_eq!(Slots4096.max_operations(), 16);
    assert_eq!(Slots4096.max_positive_reserve_sites(), 2);
    for tier in [Slots8, Slots16, Slots64, Slots256] {
        assert_eq!(tier.peak_mappings(), 3);
        assert_eq!(tier.max_operations(), 64);
        assert_eq!(tier.max_positive_reserve_sites(), 3);
    }
    let mut totals = (0, 0);
    for (source, k, first, second, returns) in [
        (REHASH, 2, 1, 14, &[2, 1, 2, 1][..]),
        (PEER, 2, 2, 3, &[0, 77, 0, 77][..]),
        (ORDINARY, 1, 1, 0, &[2, 0][..]),
    ] {
        let v = heap_map_proof::verify_with_tier(source, Slots4096).unwrap();
        assert_eq!(v.graph().tier(), Slots4096);
        assert_eq!(v.graph().source(), source);
        assert_eq!(v.graph().sites().len(), 16);
        assert_eq!(v.graph().positive_reserve_sites(), k);
        assert_eq!(v.histories().len(), (1usize << (k + 1)) - 1);
        for h in v.histories() {
            assert_eq!(h.consumed, h.responses.len());
            if h.responses.len() == k {
                let index = h.responses.iter().fold(0usize, |index, response| {
                    (index << 1) | usize::from(*response == Available)
                });
                assert_eq!(h.completion, Completion::Returned(returns[index]));
                assert_eq!(h.steps.len(), 16);
                assert!(h.steps.last().unwrap().after.owners.is_empty());
                totals.0 += 1;
            } else {
                let site = if h.responses.is_empty() {
                    first
                } else {
                    second
                };
                assert_eq!(h.completion, Completion::MissingResponse { site });
                assert_eq!(h.steps.len(), site);
                totals.1 += 1;
            }
        }
    }
    assert_eq!(totals, (10, 7));
}

#[test]
fn slots4096_exact_rehash_order_and_denied_old_state() {
    let v = heap_map_proof::verify_with_tier(REHASH, HeapMapTier::Slots4096).unwrap();
    let all = v
        .histories()
        .iter()
        .find(|h| h.responses == [Available, Available])
        .unwrap();
    let mut old = vec![Slot::default(); 2048];
    old[2047] = slot(4095, 1);
    for (i, s) in old[..11].iter_mut().enumerate() {
        *s = slot(8191 + 4096 * i as u64, 2 + i as u64);
    }
    let before = &all.steps[13].after;
    assert_eq!(before.owners[0].slots, old);
    assert_eq!(before.owners[0].len, 12);
    let mut new = vec![Slot::default(); 4096];
    new[4095] = old[0];
    new[..10].copy_from_slice(&old[1..11]);
    new[10] = old[2047];
    let grown = &all.steps[14];
    assert_eq!(grown.result, pair(1, 0));
    assert_eq!(grown.after.owners[0].slots, new);
    assert_eq!(grown.after.owners[0].identity, before.owners[0].identity);
    assert_ne!(grown.after.owners[0].backing, before.owners[0].backing);
    assert_eq!(grown.after.retired_backings, [0]);
    assert_eq!(grown.after.owners[0].len, 12);
    assert_eq!(all.steps[15].after.retired_backings, [0, 1]);
    // Independent literal cost: 12288 initialized lanes + 2048 old
    // tags + 24 payloads + (1+...+12) probe tags +36 installation
    // lanes = 14474 aligned accesses, plus allocation/release.
    assert_eq!(8 * (12288 + 2048 + 24 + 78 + 36) + 2, 115_794);
    let denied = v
        .histories()
        .iter()
        .find(|h| h.responses == [Available, Denied])
        .unwrap();
    assert_eq!(denied.steps[14].result, pair(2, 0));
    assert_eq!(denied.steps[14].after, denied.steps[13].after);
    let absent = v
        .histories()
        .iter()
        .find(|h| h.responses == [Denied, Available])
        .unwrap();
    assert_eq!(absent.steps[14].result, pair(1, 0));
    assert_eq!(
        absent.steps[14].after.owners[0].slots,
        vec![Slot::default(); 4096]
    );
    assert!(absent.steps[14].after.retired_backings.is_empty());
}

#[test]
fn slots4096_two_map_peak_noop_peer_and_ordinary_work_boundary() {
    let v = heap_map_proof::verify_with_tier(PEER, HeapMapTier::Slots4096).unwrap();
    let all = v
        .histories()
        .iter()
        .find(|h| h.responses == [Available, Available])
        .unwrap();
    let s = &all.steps;
    assert_eq!(s[3].after.owners.len(), 2);
    assert_eq!(
        s[3].after
            .owners
            .iter()
            .map(|o| o.slots.len())
            .sum::<usize>()
            * 24,
        196608
    );
    assert_ne!(s[3].after.owners[0].backing, s[3].after.owners[1].backing);
    assert_eq!(s[8].result, pair(0, 0));
    assert_eq!(s[8].after, s[7].after);
    assert_eq!(s[9].result, pair(1, 11));
    assert_eq!(
        s[9].after.owners[0].slots[4095],
        Slot {
            tag: 0,
            key: u64::MAX,
            value: 11
        }
    );
    assert_eq!(s[9].after.owners[1], s[8].after.owners[1]);
    assert_eq!(s[10].result, pair(1, 13));
    assert_eq!(
        s[11].after.owners[1].identity,
        s[10].after.owners[1].identity
    );
    assert_eq!(s[11].after.owners[1].backing, s[10].after.owners[1].backing);
    assert_eq!(s[11].after.owners[1].place, 2);
    assert_eq!(s[12].result, pair(1, 79));
    assert_eq!(s[14].result, pair(1, 77));
    assert_eq!(s[15].after.retired_backings, [0, 1]);

    let v = heap_map_proof::verify_with_tier(ORDINARY, HeapMapTier::Slots4096).unwrap();
    let all = v
        .histories()
        .iter()
        .find(|h| h.responses == [Available])
        .unwrap();
    let before = &all.steps[13].after.owners[0];
    assert_eq!(before.len, 12);
    assert_eq!(before.slots[4095], slot(4095, 1));
    let after = &all.steps[14].after.owners[0];
    assert_eq!(after.len, 13);
    assert_eq!(after.slots[11], slot(53247, 13));
    for (i, e) in before.slots.iter().enumerate() {
        if i != 11 {
            assert_eq!(after.slots[i], *e);
        }
    }
    assert_eq!(all.steps[14].result, pair(0, 0));
    // Full 4096-tag lookup, 12 occupied keys, 13 vacancy probes, 3 writes.
    assert_eq!(8 * (4096 + 12 + 13 + 3), 32_992);
    let denied = v
        .histories()
        .iter()
        .find(|h| h.responses == [Denied])
        .unwrap();
    assert_eq!(denied.steps[14].result, pair(2, 0));
    assert_eq!(denied.steps[14].after, denied.steps[13].after);
}

#[test]
fn slots4096_refuses_wrong_tier_nonpower_and_graph_work_before_proof() {
    use HeapMapTier::*;
    for source in [REHASH, PEER, ORDINARY] {
        for tier in [Slots8, Slots16, Slots64, Slots256] {
            assert!(graph::lower_source_with_tier(source, tier).is_err());
        }
        let selected = heap_map_proof::verify_minimum_tier(source).unwrap();
        assert_eq!(selected.graph().tier(), Slots4096);
        assert_eq!(
            selected.graph(),
            &graph::lower_source_with_tier(source, Slots4096).unwrap()
        );
    }
    for cap in [1, 3, 257, 4095, 4097, u64::MAX] {
        let bad = REHASH.replace(",2048)", &format!(",{cap})"));
        assert!(graph::lower_source_with_tier(&bad, Slots4096).is_err());
    }
    let bad = REHASH.replace(",2048)", ",18446744073709551616)");
    assert!(graph::lower_source_with_tier(&bad, Slots4096).is_err());
    let seventeen = REHASH.replace(
        "map_drop(m);",
        "let extra:MapLookupResult=map_get(&m,4095); map_drop(m);",
    );
    assert_eq!(
        graph::lower_source_with_tier(&seventeen, Slots4096),
        Err(graph::ProjectionError::Bounds)
    );
    let three_positive = r#"
#[verified] fn main()->u64 effects [Alloc] ensures{result==0}{
    let mut m:HashMap<u64,u64> = map_empty();
    let r1:MapReserveResult=map_try_reserve(&mut m,8);
    let r2:MapReserveResult=map_try_reserve(&mut m,8);
    let r3:MapReserveResult=map_try_reserve(&mut m,8);
    map_drop(m);
    return 0;
}
"#;
    assert_eq!(
        graph::lower_source_with_tier(three_positive, Slots4096),
        Err(graph::ProjectionError::Bounds)
    );
    assert!(heap_map_proof::verify(three_positive).is_ok());
    let false_contract = REHASH.replace("result==1 || result==2", "result==0");
    assert!(matches!(
        heap_map_proof::verify_with_tier(&false_contract, Slots4096),
        Err(ProofError::Refuted { .. })
    ));
}
