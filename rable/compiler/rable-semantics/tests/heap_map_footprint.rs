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
