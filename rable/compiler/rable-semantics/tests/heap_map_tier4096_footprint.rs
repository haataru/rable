//! Independent opt-in private sparse 4096-slot reference. At most sixteen
//! operations and two positive reserve sites per row. No generated target or
//! host allocator. Each exact schedule is compared before moving on.
use rable_semantics::{
    dynamic_map_reference::{Entry, Error},
    heap_map_reference::{
        Completion, Event, HeapMapTier as T, Operation as Op, Outcome, evaluate_tier, mappings_tier,
    },
    resource_reference::ReserveResponse as R,
};

fn member(key: u64, value: u64) -> Entry {
    Entry {
        occupied: true,
        key,
        value,
    }
}
fn pair(status: u64, value: u64) -> Outcome {
    Outcome::Pair { status, value }
}
fn count(events: &[Event]) -> usize {
    events
        .iter()
        .map(|e| {
            if matches!(e, Event::Lane { .. }) {
                8
            } else {
                1
            }
        })
        .sum()
}
const ROWS: [[R; 2]; 4] = [
    [R::Denied, R::Denied],
    [R::Denied, R::Available],
    [R::Available, R::Denied],
    [R::Available, R::Available],
];

#[test]
fn sparse4096_exact_sixteen_site_maximal_rehash_and_short_prefixes() {
    let mut ops = vec![
        Op::Empty { owner: 0 },
        Op::Reserve {
            owner: 0,
            target: 2048,
        },
    ];
    for i in 0..12 {
        ops.push(Op::Put {
            owner: 0,
            key: 4095 + i * 4096,
            value: i + 1,
        });
    }
    ops.extend([
        Op::Reserve {
            owner: 0,
            target: 4096,
        },
        Op::Drop { owner: 0 },
    ]);
    assert_eq!(ops.len(), 16);
    assert_eq!(
        evaluate_tier(T::Slots256, &ops, &[]),
        Err(Error::OutsideProfile)
    );
    for responses in ROWS {
        let ev = evaluate_tier(T::Slots4096, &ops, &responses).unwrap();
        assert_eq!(ev.tier(), T::Slots4096);
        assert_eq!(ev.completion, Completion::Finished);
        assert_eq!(ev.allocations_consumed, 2);
        let grow = &ev.steps[14];
        if responses[1] == R::Denied {
            assert_eq!(grow.before, grow.after);
            assert_eq!(grow.outcome, pair(2, 0));
            assert_eq!(
                grow.events,
                [Event::Allocate {
                    bytes: 98_304,
                    backing: None
                }]
            );
        } else {
            assert_eq!(grow.outcome, pair(1, 0));
            let table = &grow.after.owners[0];
            let backing = table.backing.unwrap();
            assert_eq!(
                grow.events[0],
                Event::Allocate {
                    bytes: 98_304,
                    backing: Some(backing)
                }
            );
            for i in 0..12_288 {
                assert_eq!(
                    grow.events[i + 1],
                    Event::Lane {
                        backing,
                        offset: i as u64 * 8,
                        value: 0,
                        write: true
                    }
                );
            }
            assert_eq!(
                mappings_tier(T::Slots4096, &grow.after).unwrap()[0]
                    .bytes
                    .len(),
                98_304
            );
            if responses[0] == R::Available {
                // The old first key is at 2047, then 11 wrapped entries
                // at 0..10. Ascending old-slot rehash inserts the first
                // key last: new4095=old0, new0..9=old1..10, new10=old2047.
                let mut old = vec![Entry::default(); 2048];
                old[2047] = member(4095, 1);
                for (i, s) in old[..11].iter_mut().enumerate() {
                    *s = member(8191 + i as u64 * 4096, 2 + i as u64);
                }
                assert_eq!(grow.before.owners[0].initialized, old);
                let mut next = vec![Entry::default(); 4096];
                next[4095] = old[0];
                next[..10].copy_from_slice(&old[1..11]);
                next[10] = old[2047];
                assert_eq!(table.initialized, next);
                assert_eq!(table.len, 12);
                assert_eq!(count(&grow.events), 115_794);
                assert_eq!(
                    grow.events.last(),
                    Some(&Event::Release {
                        bytes: 49_152,
                        backing: 0
                    })
                );
                assert_eq!(grow.after.retired_backings, [0]);
                // Old exact 49,152 + new exact 98,304; not page-rounded.
                assert_eq!(
                    mappings_tier(T::Slots4096, &grow.before).unwrap()[0]
                        .bytes
                        .len()
                        + 98_304,
                    147_456
                );
            } else {
                assert_eq!(count(&grow.events), 98_305);
                assert_eq!(table.len, 0);
                assert!(table.initialized.iter().all(|e| *e == Entry::default()));
            }
        }
        assert!(ev.steps[15].after.owners.is_empty());
        for (n, site) in [(0, 1), (1, 14)] {
            let partial = evaluate_tier(T::Slots4096, &ops, &responses[..n]).unwrap();
            assert_eq!(partial.completion, Completion::MissingResponse { site });
            assert_eq!(partial.steps, ev.steps[..site]);
            assert_eq!(partial.allocations_consumed, n);
        }
    }
}

#[test]
fn sparse4096_exact_ordinary_probe_upper_bound() {
    let mut ops = vec![
        Op::Empty { owner: 0 },
        Op::Reserve {
            owner: 0,
            target: 4096,
        },
    ];
    for i in 0..13 {
        ops.push(Op::Put {
            owner: 0,
            key: 4095 + i * 4096,
            value: i + 1,
        });
    }
    ops.push(Op::Drop { owner: 0 });
    assert_eq!(ops.len(), 16);
    let ev = evaluate_tier(T::Slots4096, &ops, &[R::Available]).unwrap();
    let last = &ev.steps[14];
    assert_eq!(last.outcome, pair(0, 0));
    assert_eq!(last.after.owners[0].len, 13);
    assert_eq!(
        last.after.owners[0].initialized[11],
        member(4095 + 12 * 4096, 13)
    );
    assert_eq!(count(&last.events), 32_992); // 4096 tags +12 keys +13 probe tags +3 writes
    let denied = evaluate_tier(T::Slots4096, &ops, &[R::Denied]).unwrap();
    assert_eq!(denied.steps[14].outcome, pair(2, 0));
    assert!(denied.steps[14].events.is_empty());
    let short = evaluate_tier(T::Slots4096, &ops, &[]).unwrap();
    assert_eq!(short.completion, Completion::MissingResponse { site: 1 });
}

#[test]
fn sparse4096_two_independent_maps_exact_peak_and_stale_move() {
    let ops = [
        Op::Empty { owner: 0 },
        Op::Empty { owner: 1 },
        Op::Reserve {
            owner: 0,
            target: 4096,
        },
        Op::Reserve {
            owner: 1,
            target: 4096,
        },
        Op::Put {
            owner: 0,
            key: u64::MAX,
            value: 77,
        },
        Op::Put {
            owner: 1,
            key: u64::MAX,
            value: 99,
        },
        Op::Remove {
            owner: 0,
            key: u64::MAX,
        },
        Op::Move { source: 1, dest: 2 },
        Op::Get {
            owner: 2,
            key: u64::MAX,
        },
        Op::Drop { owner: 0 },
        Op::Drop { owner: 2 },
    ];
    for responses in ROWS {
        let ev = evaluate_tier(T::Slots4096, &ops, &responses).unwrap();
        assert_eq!(ev.completion, Completion::Finished);
        let left = responses[0] == R::Available;
        let right = responses[1] == R::Available;
        let state = &ev.steps[5].after;
        assert_eq!(
            mappings_tier(T::Slots4096, state)
                .unwrap()
                .iter()
                .map(|m| m.bytes.len())
                .sum::<usize>(),
            98_304 * (usize::from(left) + usize::from(right))
        );
        assert_eq!(
            ev.steps[6].outcome,
            if left { pair(1, 77) } else { pair(0, 0) }
        );
        if left {
            assert_eq!(
                ev.steps[6].after.owners[0].initialized[4095],
                Entry {
                    occupied: false,
                    key: u64::MAX,
                    value: 77
                }
            );
        }
        assert_eq!(ev.steps[6].before.owners[1], ev.steps[6].after.owners[1]);
        let mut peer = ev.steps[7].before.owners[1].clone();
        peer.place = 2;
        assert_eq!(ev.steps[7].after.owners[1], peer);
        assert!(ev.steps[7].events.is_empty());
        assert_eq!(
            ev.steps[8].outcome,
            if right { pair(1, 99) } else { pair(0, 0) }
        );
        assert!(ev.steps[10].after.owners.is_empty());
        for (n, site) in [(0, 2), (1, 3)] {
            let short = evaluate_tier(T::Slots4096, &ops, &responses[..n]).unwrap();
            assert_eq!(short.completion, Completion::MissingResponse { site });
            assert_eq!(short.steps, ev.steps[..site]);
        }
    }
}

#[test]
fn sparse4096_retry_noop_and_unused_schedule_are_distinct() {
    let ops = [
        Op::Empty { owner: 0 },
        Op::Reserve {
            owner: 0,
            target: 4096,
        },
        Op::Reserve {
            owner: 0,
            target: 4096,
        },
        Op::Reserve {
            owner: 0,
            target: 0,
        },
        Op::Put {
            owner: 0,
            key: 1,
            value: 0,
        },
        Op::Get { owner: 0, key: 1 },
        Op::Drop { owner: 0 },
    ];
    for responses in ROWS {
        let ev = evaluate_tier(T::Slots4096, &ops, &responses).unwrap();
        if responses[0] == R::Available {
            assert_eq!(ev.steps[2].outcome, pair(0, 0));
            assert!(ev.steps[2].events.is_empty());
            assert_eq!(ev.allocations_consumed, 1);
            assert_eq!(ev.unused_allocations, 1);
            let short = evaluate_tier(T::Slots4096, &ops, &responses[..1]).unwrap();
            assert_eq!(short.completion, Completion::Finished);
            assert_eq!(short.steps, ev.steps);
            assert_eq!(short.unused_allocations, 0);
        } else {
            assert_eq!(ev.allocations_consumed, 2);
            assert_eq!(
                ev.steps[2].outcome,
                if responses[1] == R::Available {
                    pair(1, 0)
                } else {
                    pair(2, 0)
                }
            );
            let short = evaluate_tier(T::Slots4096, &ops, &responses[..1]).unwrap();
            assert_eq!(short.completion, Completion::MissingResponse { site: 2 });
            assert_eq!(short.steps, ev.steps[..2]);
        }
        assert_eq!(ev.steps[3].outcome, pair(0, 0));
        assert!(ev.steps[3].events.is_empty());
        assert_eq!(
            ev.steps[5].outcome,
            if responses.contains(&R::Available) {
                pair(1, 0)
            } else {
                pair(0, 0)
            }
        );
    }
    assert_eq!(
        evaluate_tier(T::Slots4096, &ops, &[]).unwrap().completion,
        Completion::MissingResponse { site: 1 }
    );
}

#[test]
fn sparse4096_never_treats_outside_sparse_profile_as_oom() {
    for cap in [1, 3, 1025, 2049, 4097, 8192, u64::MAX] {
        let ops = [
            Op::Empty { owner: 0 },
            Op::Reserve {
                owner: 0,
                target: cap,
            },
            Op::Drop { owner: 0 },
        ];
        assert_eq!(
            evaluate_tier(T::Slots4096, &ops, &[R::Denied]),
            Err(Error::OutsideProfile)
        );
    }
    let mut too_many = vec![
        Op::Empty { owner: 0 },
        Op::Reserve {
            owner: 0,
            target: 4096,
        },
    ];
    too_many.extend(std::iter::repeat_n(
        Op::Reserve {
            owner: 0,
            target: 0,
        },
        14,
    ));
    too_many.push(Op::Drop { owner: 0 });
    assert_eq!(too_many.len(), 17);
    assert_eq!(
        evaluate_tier(T::Slots4096, &too_many, &[]),
        Err(Error::OutsideProfile)
    );
    let too_many_grants = [
        Op::Empty { owner: 0 },
        Op::Reserve {
            owner: 0,
            target: 2,
        },
        Op::Reserve {
            owner: 0,
            target: 2,
        },
        Op::Reserve {
            owner: 0,
            target: 4096,
        },
        Op::Drop { owner: 0 },
    ];
    assert_eq!(
        evaluate_tier(T::Slots4096, &too_many_grants, &[]),
        Err(Error::OutsideProfile)
    );
    let short_ops = [
        Op::Empty { owner: 0 },
        Op::Reserve {
            owner: 0,
            target: 4096,
        },
        Op::Drop { owner: 0 },
    ];
    assert_eq!(
        evaluate_tier(T::Slots4096, &short_ops, &[R::Available; 3]),
        Err(Error::OutsideProfile)
    );
}

#[test]
fn sparse4096_wrong_tier_is_not_an_authenticated_missing_response() {
    use rable_semantics::heap_map_comparison::{Mismatch, compare_machine, compare_machine_tier};
    use rable_x86_model::{HeapMapMissingResponse, HeapMapModelRun};
    let ops = [
        Op::Empty { owner: 0 },
        Op::Reserve {
            owner: 0,
            target: 4096,
        },
        Op::Drop { owner: 0 },
    ];
    let expected = evaluate_tier(T::Slots4096, &ops, &[]).unwrap();
    let fabricated = HeapMapModelRun::MissingResponse(HeapMapMissingResponse {
        mode: rable_x86_model::HeapMapMode::Map,
        tier: T::Slots256,
        site: 1,
        offset: 0,
        args: [1, 4096, 0, 0],
        operations: vec![],
        allocations_consumed: 0,
        requested_bytes: 98_304,
        owners: vec![],
        tables: vec![],
        mappings: vec![],
    });
    assert_eq!(
        compare_machine(&expected, &fabricated)
            .unwrap_err()
            .mismatch,
        Mismatch::Tier
    );
    assert_eq!(
        compare_machine_tier(T::Slots4096, &expected, &fabricated)
            .unwrap_err()
            .mismatch,
        Mismatch::Tier
    );
}
