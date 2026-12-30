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
