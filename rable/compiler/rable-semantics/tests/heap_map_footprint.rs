//! The aligned footprint is separate from the logical packed arithmetic.
//! No target launch or allocator; this corpus asserts exact expected traces.
use rable_semantics::{
    dynamic_map_reference::Error,
    heap_map_reference::{Completion, Event, Operation as Op, Outcome, evaluate, mappings},
    resource_reference::ReserveResponse as R,
};

fn lane(backing: u64, offset: u64, value: u64, write: bool) -> Event {
    Event::Lane {
        backing,
        offset,
        value,
        write,
    }
}

fn pair(status: u64, value: u64) -> Outcome {
    Outcome::Pair { status, value }
}

#[test]
fn exact_heap_footprint_collision_removal_and_cleanup() {
    let ops = [
        Op::Empty { owner: 0 },
        Op::Reserve {
            owner: 0,
            target: 2,
        },
        Op::Put {
            owner: 0,
            key: 3,
            value: u64::MAX,
        },
        Op::Put {
            owner: 0,
            key: 7,
            value: 0,
        },
        Op::Put {
            owner: 0,
            key: 9,
            value: 2,
        }, // full after a complete cyclic scan
        Op::Remove { owner: 0, key: 3 },
        Op::Get { owner: 0, key: 7 }, // must cross the hole left at slot 1
        Op::Put {
            owner: 0,
            key: 7,
            value: 0,
        }, // same-value write is observed
        Op::Drop { owner: 0 },
    ];
    let result = evaluate(&ops, &[R::Available]).unwrap();
    assert_eq!(result.completion, Completion::Finished);
    assert_eq!(result.allocations_consumed, 1);
    let first = &result.steps[1];
    assert_eq!(
        first.events,
        [
            Event::Allocate {
                bytes: 48,
                backing: Some(0)
            },
            lane(0, 0, 0, true),
            lane(0, 8, 0, true),
            lane(0, 16, 0, true),
            lane(0, 24, 0, true),
            lane(0, 32, 0, true),
            lane(0, 40, 0, true)
        ]
    );
    assert_eq!(mappings(&first.after).unwrap()[0].bytes, [0; 48]);
    assert_eq!(result.steps[2].outcome, pair(0, 0));
    assert_eq!(
        result.steps[2].events,
        [
            lane(0, 0, 0, false),
            lane(0, 24, 0, false),
            lane(0, 24, 0, false),
            lane(0, 32, 3, true),
            lane(0, 40, u64::MAX, true),
            lane(0, 24, 1, true)
        ]
    );
    assert_eq!(result.steps[4].outcome, pair(2, 0));
    assert!(
        !result.steps[4]
            .events
            .iter()
            .any(|e| matches!(e, Event::Lane { write: true, .. }))
    );
    assert_eq!(result.steps[5].outcome, pair(1, u64::MAX));
    let stale = &mappings(&result.steps[5].after).unwrap()[0].bytes;
    assert_eq!(stale[24..32], [0; 8]);
    assert_eq!(stale[32..40], 3u64.to_le_bytes());
    assert_eq!(stale[40..48], u64::MAX.to_le_bytes());
    assert_eq!(result.steps[6].outcome, pair(1, 0));
    assert_eq!(
        result.steps[6].events,
        [
            lane(0, 0, 1, false),
            lane(0, 8, 7, false),
            lane(0, 24, 0, false),
            lane(0, 16, 0, false)
        ]
    );
    assert_eq!(result.steps[7].outcome, pair(1, 0));
    assert_eq!(result.steps[7].events.last(), Some(&lane(0, 16, 0, true)));
    assert_eq!(
        result.steps[8].events,
        [Event::Release {
            backing: 0,
            bytes: 48
        }]
    );
    assert!(mappings(&result.steps[8].after).unwrap().is_empty());
}

#[test]
fn full_and_short_histories_preserve_peer_and_denial() {
    let ops = [
        Op::Empty { owner: 0 },
        Op::Reserve {
            owner: 0,
            target: 2,
        },
        Op::Put {
            owner: 0,
            key: 5,
            value: 11,
        },
        Op::Empty { owner: 1 },
        Op::Reserve {
            owner: 1,
            target: 2,
        },
        Op::Put {
            owner: 1,
            key: 5,
            value: 29,
        },
        Op::Reserve {
            owner: 0,
            target: 4,
        },
        Op::Move { source: 0, dest: 2 },
        Op::Get { owner: 2, key: 5 },
        Op::Get { owner: 1, key: 5 },
        Op::Drop { owner: 1 },
        Op::Drop { owner: 2 },
    ];
    for bits in 0..8 {
        let schedule: Vec<_> = (0..3)
            .map(|i| {
                if bits & (1 << i) == 0 {
                    R::Denied
                } else {
                    R::Available
                }
            })
            .collect();
        let result = evaluate(&ops, &schedule).unwrap();
        assert_eq!(result.completion, Completion::Finished);
        assert_eq!(result.allocations_consumed, 3);
        let growth = &result.steps[6];
        assert_eq!(growth.before.owners[1], growth.after.owners[1]);
        if schedule[2] == R::Denied {
            assert_eq!(growth.outcome, pair(2, 0));
            assert_eq!(growth.before, growth.after);
            assert_eq!(
                growth.events,
                [Event::Allocate {
                    bytes: 96,
                    backing: None
                }]
            );
        } else {
            assert_eq!(growth.outcome, pair(1, 0));
            let new = growth.after.owners[0].backing.unwrap();
            assert_eq!(
                growth.events[0],
                Event::Allocate {
                    bytes: 96,
                    backing: Some(new)
                }
            );
            for i in 0..12 {
                assert_eq!(growth.events[i + 1], lane(new, i as u64 * 8, 0, true));
            }
            if let Some(old) = growth.before.owners[0].backing {
                assert_eq!(
                    growth.events.last(),
                    Some(&Event::Release {
                        backing: old,
                        bytes: 48
                    })
                );
                assert_ne!(old, new);
            }
        }
        assert_eq!(
            result.steps[8].outcome,
            if schedule[0] == R::Available {
                pair(1, 11)
            } else {
                pair(0, 0)
            }
        );
        assert_eq!(
            result.steps[9].outcome,
            if schedule[1] == R::Available {
                pair(1, 29)
            } else {
                pair(0, 0)
            }
        );
        assert!(result.steps[7].events.is_empty());
        assert!(
            mappings(&result.steps.last().unwrap().after)
                .unwrap()
                .is_empty()
        );
        for n in 0..3 {
            let short = evaluate(&ops, &schedule[..n]).unwrap();
            let site = [1, 4, 6][n];
            assert_eq!(short.completion, Completion::MissingResponse { site });
            assert_eq!(short.steps, result.steps[..site]);
            assert_eq!(short.allocations_consumed, n);
        }
    }
}

#[test]
fn invalid_profile_cleanup_and_noop_are_not_oom() {
    let init = Op::Empty { owner: 0 };
    let drop = Op::Drop { owner: 0 };
    assert_eq!(
        evaluate(
            &[
                init,
                Op::Reserve {
                    owner: 0,
                    target: 16
                },
                drop
            ],
            &[R::Denied]
        ),
        Err(Error::OutsideProfile)
    );
    assert_eq!(
        evaluate(
            &[
                init,
                Op::Reserve {
                    owner: 0,
                    target: 3
                },
                drop
            ],
            &[]
        ),
        Err(Error::OutsideProfile)
    );
    assert_eq!(evaluate(&[init], &[]), Err(Error::Invariant));
    assert_eq!(
        evaluate(&[init, drop, Op::Get { owner: 0, key: 0 }], &[]),
        Err(Error::UnknownPlace)
    );
    let result = evaluate(
        &[
            init,
            Op::Reserve {
                owner: 0,
                target: 0,
            },
            drop,
        ],
        &[R::Denied],
    )
    .unwrap();
    assert_eq!(result.steps[1].outcome, pair(0, 0));
    assert!(result.steps[1].events.is_empty());
    assert_eq!(result.allocations_consumed, 0);
    assert_eq!(result.unused_allocations, 1);
}

#[test]
fn raw_observer_records_require_identity_bytes_and_exact_accesses() {
    use rable_semantics::heap_map_comparison::{
        Kind, Mismatch, ObservedEvent as E, ObservedMapping, ObservedMissing, ObservedStep,
        ObservedTable, compare_completed_prefix, compare_finished, compare_missing,
    };
    let ops = [
        Op::Empty { owner: 0 },
        Op::Reserve {
            owner: 0,
            target: 2,
        },
        Op::Move { source: 0, dest: 1 },
        Op::Drop { owner: 1 },
    ];
    let expected = evaluate(&ops, &[R::Available]).unwrap();
    let base = 0x1000;
    let token = 1;
    let mapping = ObservedMapping {
        base,
        bytes: vec![0; 48],
    };
    let empty = ObservedTable {
        token,
        base: 0,
        capacity_bytes: 0,
        initialized_bytes: 0,
    };
    let live = ObservedTable {
        token,
        base,
        capacity_bytes: 48,
        initialized_bytes: 48,
    };
    let zeroes = (0..48).map(|offset| E::Access {
        address: base + offset,
        byte: 0,
        write: true,
    });
    let mut allocation = vec![E::Allocate {
        bytes: 48,
        base: Some(base),
    }];
    allocation.extend(zeroes);
    let records = vec![
        ObservedStep {
            site: 0,
            kind: Kind::Create,
            args: [0; 4],
            result: [token, 0],
            owners_before: vec![],
            owners_after: vec![(0, token)],
            table_before: vec![],
            table_after: vec![empty],
            before: vec![],
            after: vec![],
            events: vec![],
        },
        ObservedStep {
            site: 1,
            kind: Kind::Reserve,
            args: [token, 2, 0, 0],
            result: [1, 0],
            owners_before: vec![(0, token)],
            owners_after: vec![(0, token)],
            table_before: vec![empty],
            table_after: vec![live],
            before: vec![],
            after: vec![mapping.clone()],
            events: allocation,
        },
        ObservedStep {
            site: 2,
            kind: Kind::Move,
            args: [token, 0, 0, 0],
            result: [token, 0],
            owners_before: vec![(0, token)],
            owners_after: vec![(1, token)],
            table_before: vec![live],
            table_after: vec![live],
            before: vec![mapping.clone()],
            after: vec![mapping.clone()],
            events: vec![],
        },
        ObservedStep {
            site: 3,
            kind: Kind::Drop,
            args: [token, 0, 0, 0],
            result: [0, 0],
            owners_before: vec![(1, token)],
            owners_after: vec![],
            table_before: vec![live],
            table_after: vec![],
            before: vec![mapping],
            after: vec![],
            events: vec![E::Release { base, bytes: 48 }],
        },
    ];
    assert_eq!(compare_completed_prefix(&expected, &records), Ok(()));
    let mut corrupt = records.clone();
    corrupt[1].events.remove(11); // unchanged memory cannot hide a missing explicit init
    assert_eq!(
        compare_completed_prefix(&expected, &corrupt)
            .unwrap_err()
            .mismatch,
        Mismatch::Event
    );
    let mut corrupt = records.clone();
    corrupt[2].owners_after[0].0 = 0;
    assert_eq!(
        compare_completed_prefix(&expected, &corrupt)
            .unwrap_err()
            .mismatch,
        Mismatch::OwnerBinding
    );
    let mut corrupt = records.clone();
    corrupt[1].table_after[0].initialized_bytes = 47;
    assert_eq!(
        compare_completed_prefix(&expected, &corrupt)
            .unwrap_err()
            .mismatch,
        Mismatch::TableBinding
    );
    let mut corrupt = records.clone();
    corrupt[2].after[0].bytes[47] = 9;
    assert_eq!(
        compare_completed_prefix(&expected, &corrupt)
            .unwrap_err()
            .mismatch,
        Mismatch::MappingBytes
    );
    let mut corrupt = records.clone();
    corrupt[3].events[0] = E::Release { base, bytes: 4096 };
    assert_eq!(
        compare_completed_prefix(&expected, &corrupt)
            .unwrap_err()
            .mismatch,
        Mismatch::Event
    );
    let mut corrupt = records.clone();
    corrupt[1].args[1] = 4;
    assert_eq!(
        compare_completed_prefix(&expected, &corrupt)
            .unwrap_err()
            .mismatch,
        Mismatch::Arguments
    );
    let mut corrupt = records.clone();
    corrupt[1].result[0] = 0;
    assert_eq!(
        compare_completed_prefix(&expected, &corrupt)
            .unwrap_err()
            .mismatch,
        Mismatch::Result
    );
    let short = evaluate(&ops, &[]).unwrap();
    assert_eq!(short.completion, Completion::MissingResponse { site: 1 });
    assert_eq!(compare_completed_prefix(&short, &records[..1]), Ok(()));
    assert_eq!(compare_finished(&expected, &records, 1, 0), Ok(()));
    assert_eq!(
        compare_finished(&expected, &records, 0, 1)
            .unwrap_err()
            .mismatch,
        Mismatch::AllocationConsumption
    );
    assert_eq!(
        compare_finished(&short, &records[..1], 0, 0)
            .unwrap_err()
            .mismatch,
        Mismatch::Completion
    );
    let missing = ObservedMissing {
        site: 1,
        args: [token, 2, 0, 0],
        requested_bytes: 48,
        allocations_consumed: 0,
        owners: vec![(0, token)],
        tables: vec![empty],
        mappings: vec![],
    };
    assert_eq!(compare_missing(&short, &records[..1], &missing), Ok(()));
    let mut corrupt = missing.clone();
    corrupt.requested_bytes = 96;
    assert_eq!(
        compare_missing(&short, &records[..1], &corrupt)
            .unwrap_err()
            .mismatch,
        Mismatch::Arguments
    );
    let mut corrupt = missing.clone();
    corrupt.site = 2;
    assert_eq!(
        compare_missing(&short, &records[..1], &corrupt)
            .unwrap_err()
            .mismatch,
        Mismatch::Completion
    );
    let mut corrupt = missing.clone();
    corrupt.allocations_consumed = 1;
    assert_eq!(
        compare_missing(&short, &records[..1], &corrupt)
            .unwrap_err()
            .mismatch,
        Mismatch::AllocationConsumption
    );
    let mut corrupt = missing;
    corrupt.tables[0].base = base;
    assert_eq!(
        compare_missing(&short, &records[..1], &corrupt)
            .unwrap_err()
            .mismatch,
        Mismatch::TableBinding
    );
    assert_eq!(
        compare_completed_prefix(&short, &records)
            .unwrap_err()
            .mismatch,
        Mismatch::StepCount
    );
}

#[test]
fn static_graph_preflight_covers_unreached_tail_and_zero_reserves() {
    let mut ops = vec![Op::Empty { owner: 0 }];
    ops.extend(std::iter::repeat_n(
        Op::Reserve {
            owner: 0,
            target: 0,
        },
        8,
    ));
    ops.push(Op::Drop { owner: 0 });
    let result = evaluate(&ops, &[]).unwrap();
    assert_eq!(result.completion, Completion::Finished);
    assert_eq!(result.allocations_consumed, 0);
    let invalid = [
        Op::Empty { owner: 0 },
        Op::Reserve {
            owner: 0,
            target: 2,
        },
        Op::Drop { owner: 0 },
        Op::Get { owner: 0, key: 4 },
    ];
    assert_eq!(evaluate(&invalid, &[]), Err(Error::UnknownPlace));
}
