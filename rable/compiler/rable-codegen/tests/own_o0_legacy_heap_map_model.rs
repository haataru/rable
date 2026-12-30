#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use rable_codegen::{OwnO0Error, validate_experimental_own_legacy_heap_map};
use rable_mir::heap_map_graph::HeapMapTier;
use rable_semantics::{
    HeapMapModelRun,
    resource_reference::ReserveResponse::{Available, Denied},
};

#[test]
fn exact_all_five_original_classified_legacy_map_model_reports_no_launch() {
    for (source, tier, bound, normal) in [
        (
            include_str!("fixtures/public_heap_map_collision.rb"),
            HeapMapTier::Slots8,
            1,
            37,
        ),
        (
            include_str!("fixtures/public_heap_map_16.rb"),
            HeapMapTier::Slots16,
            1,
            61,
        ),
        (
            include_str!("fixtures/public_heap_map_64.rb"),
            HeapMapTier::Slots64,
            3,
            107,
        ),
        (
            include_str!("fixtures/public_heap_map_256.rb"),
            HeapMapTier::Slots256,
            2,
            113,
        ),
        (
            include_str!("fixtures/public_heap_map_4096.rb"),
            HeapMapTier::Slots4096,
            2,
            89,
        ),
    ] {
        // Distinct exact sources, never a fixed fixture lookup.
        let source = format!("{source}\n");
        let report = validate_experimental_own_legacy_heap_map(&source).unwrap();
        assert_eq!(report.source(), source);
        assert_eq!(report.tier(), tier);
        assert_eq!(report.reserve_bound(), bound);
        assert_eq!(report.normal_status(), normal);
        assert_eq!(
            report.runtime_correspondence_counts(),
            (
                (tier != HeapMapTier::Slots8).then_some(tier.max_slots()),
                6,
                98,
                96,
                520,
                6
            )
        );
        assert!(report.checked_statuses().contains(&normal));
        let (full, short_complete, short_incomplete) = report.history_counts();
        assert_eq!(full, 1 << bound);
        assert_eq!(short_complete + short_incomplete, (1 << bound) - 1);
        assert_eq!(report.histories().len(), (1 << (bound + 1)) - 1);
        let mut rows = report.histories().iter();
        for len in 0..=bound {
            for mask in 0..(1usize << len) {
                let schedule = (0..len)
                    .rev()
                    .map(|bit| {
                        if mask & (1 << bit) != 0 {
                            Available
                        } else {
                            Denied
                        }
                    })
                    .collect::<Vec<_>>();
                let row = rows.next().unwrap();
                assert_eq!(row.schedule(), schedule);
                match row.outcome() {
                    HeapMapModelRun::Complete(o) => {
                        assert_eq!(o.allocations_consumed + o.unused_allocations, len);
                        if len == bound && schedule.iter().all(|&r| r == Available) {
                            assert_eq!(o.elf.exit_arg, u64::from(normal));
                        }
                    }
                    HeapMapModelRun::MissingResponse(o) => {
                        assert!(len < bound);
                        assert_eq!(o.allocations_consumed, len);
                    }
                }
            }
        }
        assert!(rows.next().is_none());
        if tier == HeapMapTier::Slots4096 {
            let (peak, events) = report.sparse_extents().unwrap();
            assert_eq!(peak, (512 + 4096) * 24);
            assert!(events > 0 && events <= 1_048_576);
        } else {
            assert_eq!(report.sparse_extents(), None);
        }
    }
}

#[test]
fn exact_legacy_map_report_keeps_typed_source_disjoint_and_no_retry_no_launch() {
    let typed = include_str!("fixtures/public_typed_heap_map_status.rb");
    assert!(matches!(
        validate_experimental_own_legacy_heap_map(typed),
        Err(OwnO0Error::RouteRejected(_))
    ));
    let source = include_str!("fixtures/public_heap_map_collision.rb");
    for rejected in [
        source.replace("result==0 || result==37", "result==0"),
        source.replace("map_drop(moved);", ""),
        source.replace(
            "map_try_reserve(&mut readings,4)",
            "map_try_reserve(&mut readings,5)",
        ),
    ] {
        assert!(matches!(
            validate_experimental_own_legacy_heap_map(&rejected),
            Err(OwnO0Error::RouteRejected(_))
        ));
    }
    let different = source.replace("37", "38");
    let report = validate_experimental_own_legacy_heap_map(&different).unwrap();
    assert_eq!(report.source(), different);
    assert_eq!(report.normal_status(), 38);
}

#[test]
fn exact_legacy_map_model_original_zero_and_short_completed_schedules_no_launch() {
    let source = include_str!("../src/heap_map_gate_fixtures/zero_and_noop.rb");
    let report = validate_experimental_own_legacy_heap_map(source).unwrap();
    assert_eq!(report.history_counts(), (4, 1, 2));
    assert_eq!(report.normal_status(), 0);
    for row in report.histories() {
        if row.schedule() == [Available] {
            let HeapMapModelRun::Complete(o) = row.outcome() else {
                panic!("short already-satisfied reserve must complete");
            };
            assert_eq!(o.allocations_consumed, 1);
            assert_eq!(o.elf.exit_arg, 0);
        }
    }
    let empty = r#"
#[verified]
fn main()->u64 effects [Alloc] ensures{result==0}{
    let mut m:HashMap<u64,u64> = map_empty();
    let reserved:MapReserveResult=map_try_reserve(&mut m,0);
    map_drop(m);
    return reserved.status;
}
"#;
    let report = validate_experimental_own_legacy_heap_map(empty).unwrap();
    assert_eq!(report.reserve_bound(), 0);
    assert_eq!(report.history_counts(), (1, 0, 0));
    assert_eq!(report.normal_status(), 0);
    assert_eq!(report.histories()[0].schedule(), []);
}

#[test]
fn exact_legacy_map_linked_model_all_five_tiers_replays_original_histories_no_launch() {
    use rable_codegen::{OwnO0HeapObjectRoute, compile_experimental_own_legacy_heap_map_linked};
    use rable_logic::heap_map_proof::verify_minimum_tier;
    let route = OwnO0HeapObjectRoute::LegacyMap;
    for (source, tier, bound, normal) in [
        (
            include_str!("fixtures/public_heap_map_collision.rb"),
            HeapMapTier::Slots8,
            1,
            37,
        ),
        (
            include_str!("fixtures/public_heap_map_16.rb"),
            HeapMapTier::Slots16,
            1,
            61,
        ),
        (
            include_str!("fixtures/public_heap_map_64.rb"),
            HeapMapTier::Slots64,
            3,
            107,
        ),
        (
            include_str!("fixtures/public_heap_map_256.rb"),
            HeapMapTier::Slots256,
            2,
            113,
        ),
        (
            include_str!("fixtures/public_heap_map_4096.rb"),
            HeapMapTier::Slots4096,
            2,
            89,
        ),
    ] {
        let source = format!("{source}\n");
        let proof = verify_minimum_tier(&source).unwrap();
        let a = compile_experimental_own_legacy_heap_map_linked(&proof, route).unwrap();
        assert_eq!(a.route(), route);
        assert!(a.bytes().starts_with(b"\x7fELF"));
        let r = a.report();
        assert_eq!(r.source(), source);
        assert_eq!(r.tier(), tier);
        assert_eq!(r.reserve_bound(), bound);
        assert_eq!(r.normal_status(), normal);
        assert_eq!(r.histories().len(), (1 << (bound + 1)) - 1);
        let (full, short_complete, short_incomplete) = r.history_counts();
        assert_eq!(full, 1 << bound);
        assert_eq!(short_complete + short_incomplete, (1 << bound) - 1);
        assert_eq!(
            r.runtime_correspondence_counts(),
            (
                (tier != HeapMapTier::Slots8).then_some(tier.max_slots()),
                6,
                98,
                96,
                520,
                6
            )
        );
        if tier == HeapMapTier::Slots4096 {
            let (peak, events) = r.sparse_extents().unwrap();
            assert_eq!(peak, (512 + 4096) * 24);
            assert!(events > 0 && events <= 1_048_576);
        }
        let bytes = a.bytes().to_vec();
        a.check_binding(&proof, route).unwrap();
        assert_eq!(a.bytes(), bytes);
    }
}

#[test]
fn exact_legacy_map_linked_model_original_short_and_detached_proof_no_retry_no_launch() {
    use rable_codegen::{OwnO0HeapObjectRoute, compile_experimental_own_legacy_heap_map_linked};
    use rable_logic::heap_map_proof::{verify_minimum_tier, verify_with_tier};
    let route = OwnO0HeapObjectRoute::LegacyMap;
    let source = include_str!("../src/heap_map_gate_fixtures/zero_and_noop.rb");
    let proof = verify_minimum_tier(source).unwrap();
    let detached = verify_minimum_tier(source).unwrap();
    let wider = verify_with_tier(source, HeapMapTier::Slots16).unwrap();
    assert!(matches!(
        compile_experimental_own_legacy_heap_map_linked(&wider, route),
        Err(OwnO0Error::RouteRejected(_))
    ));
    for wrong in [
        OwnO0HeapObjectRoute::TypedMap,
        OwnO0HeapObjectRoute::TypedSet,
    ] {
        assert!(matches!(
            compile_experimental_own_legacy_heap_map_linked(&proof, wrong),
            Err(OwnO0Error::RouteRejected(_))
        ));
    }
    let a = compile_experimental_own_legacy_heap_map_linked(&proof, route).unwrap();
    assert_eq!(a.report().history_counts(), (4, 1, 2));
    assert!(a.check_binding(&detached, route).is_err());
    assert!(
        a.check_binding(&proof, OwnO0HeapObjectRoute::TypedMap)
            .is_err()
    );
    assert!(a.check_binding(&wider, route).is_err());
    a.check_binding(&proof, route).unwrap();
    let source_a = include_str!("fixtures/public_heap_map_collision.rb");
    let source_b = source_a.replace("map_put(&mut readings,4,73)", "map_put(&mut readings,4,74)");
    assert_ne!(source_a, source_b);
    let p1 = verify_minimum_tier(source_a).unwrap();
    let p2 = verify_minimum_tier(&source_b).unwrap();
    let a1 = compile_experimental_own_legacy_heap_map_linked(&p1, route).unwrap();
    let a2 = compile_experimental_own_legacy_heap_map_linked(&p2, route).unwrap();
    assert_eq!(a1.report().normal_status(), a2.report().normal_status());
    assert_ne!(a1.bytes(), a2.bytes());
    assert!(a1.check_binding(&p2, route).is_err());
    a1.check_binding(&p1, route).unwrap();
    a2.check_binding(&p2, route).unwrap();
}
