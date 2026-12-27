//! Independent bounded 256-slot semantic/footprint cases. The full graph
//! has at most 64 operation sites. No native image or host allocator.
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
fn choices(k: usize) -> impl Iterator<Item = Vec<R>> {
    (0..1 << k).map(move |bits| {
        (0..k)
            .map(|i| {
                if bits & (1 << i) == 0 {
                    R::Denied
                } else {
                    R::Available
                }
            })
            .collect()
    })
}

#[test]
fn tier256_exact_maximal_source_rehash_event_count_and_short_histories() {
    let mut ops = vec![
        Op::Empty { owner: 0 },
        Op::Reserve {
            owner: 0,
            target: 128,
        },
    ];
    for i in 0..60 {
        ops.push(Op::Put {
            owner: 0,
            key: i * 256 + 255,
            value: i + 1,
        });
    }
    ops.extend([
        Op::Reserve {
            owner: 0,
            target: 256,
        },
        Op::Drop { owner: 0 },
    ]);
    assert_eq!(ops.len(), 64);
    assert_eq!(
        evaluate_tier(T::Slots64, &ops, &[]),
        Err(Error::OutsideProfile)
    );
    for responses in choices(2) {
        let evaluation = evaluate_tier(T::Slots256, &ops, &responses).unwrap();
        assert_eq!(evaluation.tier(), T::Slots256);
        assert_eq!(evaluation.completion, Completion::Finished);
        assert_eq!(evaluation.allocations_consumed, 2);
        let growth = &evaluation.steps[62];
        if responses[1] == R::Denied {
            assert_eq!(growth.before, growth.after);
            assert_eq!(growth.outcome, pair(2, 0));
            assert_eq!(
                growth.events,
                [Event::Allocate {
                    bytes: 6144,
                    backing: None
                }]
            );
        } else {
            assert_eq!(growth.outcome, pair(1, 0));
            let table = &growth.after.owners[0];
            let backing = table.backing.unwrap();
            assert_eq!(
                growth.events[0],
                Event::Allocate {
                    bytes: 6144,
                    backing: Some(backing)
                }
            );
            for i in 0..768 {
                assert_eq!(
                    growth.events[i + 1],
                    Event::Lane {
                        backing,
                        offset: i as u64 * 8,
                        value: 0,
                        write: true
                    }
                );
            }
            if responses[0] == R::Available {
                // Maximal source occupancy: 60 members collide in one home
                // bucket. The old 128-slot table wraps from slot127; new
                // rehash visits old slots0..127, moving first inserted last.
                assert_eq!(count(&growth.events), 24_210);
                assert_eq!(
                    growth.events.last(),
                    Some(&Event::Release {
                        bytes: 3072,
                        backing: 0
                    })
                );
                assert_eq!(table.initialized[255], member(511, 2));
                for (i, &entry) in table.initialized[..58].iter().enumerate() {
                    assert_eq!(entry, member((i as u64 + 2) * 256 + 255, i as u64 + 3));
                }
                assert_eq!(table.initialized[58], member(255, 1));
                assert_eq!(table.len, 60);
                assert!(
                    table.initialized[59..255]
                        .iter()
                        .all(|e| *e == Entry::default())
                );
                assert_eq!(growth.after.retired_backings, [0]);
            } else {
                assert_eq!(count(&growth.events), 6_145);
                assert_eq!(table.len, 0);
                assert!(table.initialized.iter().all(|e| *e == Entry::default()));
            }
            assert_eq!(
                mappings_tier(T::Slots256, &growth.after).unwrap()[0]
                    .bytes
                    .len(),
                6144
            );
        }
        assert!(evaluation.steps[63].after.owners.is_empty());
        for (n, site) in [(0, 1), (1, 62)] {
            let partial = evaluate_tier(T::Slots256, &ops, &responses[..n]).unwrap();
            assert_eq!(partial.completion, Completion::MissingResponse { site });
            assert_eq!(partial.allocations_consumed, n);
            assert_eq!(partial.steps, evaluation.steps[..site]);
        }
    }
}

#[test]
fn tier256_maximal_ordinary_probe_count() {
    let mut ops = vec![
        Op::Empty { owner: 0 },
        Op::Reserve {
            owner: 0,
            target: 256,
        },
    ];
    for i in 0..61 {
        ops.push(Op::Put {
            owner: 0,
            key: i * 256 + 255,
            value: i + 1,
        });
    }
    ops.push(Op::Drop { owner: 0 });
    assert_eq!(ops.len(), 64);
    let evaluation = evaluate_tier(T::Slots256, &ops, &[R::Available]).unwrap();
    let last = &evaluation.steps[62];
    assert_eq!(last.outcome, pair(0, 0));
    assert_eq!(count(&last.events), 3040); // 256 tags + 60 keys + 61 probe tags +3 writes
    assert_eq!(last.after.owners[0].len, 61);
    assert_eq!(
        last.after.owners[0].initialized[59],
        member(60 * 256 + 255, 61)
    );
    assert_eq!(last.after.owners[0].initialized[60], Entry::default());
}

#[test]
fn tier256_two_live_mappings_and_temporary_growth_are_independent() {
    let mut ops = vec![
        Op::Empty { owner: 0 },
        Op::Empty { owner: 1 },
        Op::Reserve {
            owner: 0,
            target: 128,
        },
        Op::Reserve {
            owner: 1,
            target: 256,
        },
        Op::Put {
            owner: 1,
            key: u64::MAX,
            value: 13,
        },
    ];
    for i in 0..50 {
        ops.push(Op::Put {
            owner: 0,
            key: i * 256 + 255,
            value: i + 1,
        });
    }
    ops.extend([
        Op::Reserve {
            owner: 0,
            target: 256,
        },
        Op::Get { owner: 0, key: 255 },
        Op::Remove { owner: 0, key: 511 },
        Op::Put {
            owner: 0,
            key: 12543,
            value: 99,
        },
        Op::Get {
            owner: 1,
            key: u64::MAX,
        },
        Op::Drop { owner: 0 },
        Op::Drop { owner: 1 },
    ]);
    assert_eq!(ops.len(), 62);
    for responses in choices(3) {
        let ev = evaluate_tier(T::Slots256, &ops, &responses).unwrap();
        assert_eq!(ev.completion, Completion::Finished);
        let growth = &ev.steps[55];
        assert_eq!(growth.before.owners[1], growth.after.owners[1]);
        let previous = responses[0] == R::Available;
        if responses[2] == R::Denied {
            assert_eq!(growth.before, growth.after);
        } else if previous {
            assert_eq!(count(&growth.events), 19_370);
            assert_eq!(
                growth.events.last(),
                Some(&Event::Release {
                    bytes: 3072,
                    backing: 0
                })
            );
            if responses[1] == R::Available {
                // old3072 + independent peer6144 + new6144 = 15360 peak,
                // with exactly two live mappings after retiring only old.
                let a = mappings_tier(T::Slots256, &growth.before).unwrap();
                let b = mappings_tier(T::Slots256, &growth.after).unwrap();
                assert_eq!(a.iter().map(|m| m.bytes.len()).sum::<usize>() + 6144, 15360);
                assert_eq!(b.iter().map(|m| m.bytes.len()).sum::<usize>(), 12288);
                assert_eq!(a[1], b[0]);
                assert_eq!(growth.after.retired_backings, [0]);
            }
        }
        assert_eq!(
            ev.steps[56].outcome,
            if previous { pair(1, 1) } else { pair(0, 0) }
        );
        assert_eq!(
            ev.steps[57].outcome,
            if previous { pair(1, 2) } else { pair(0, 0) }
        );
        assert_eq!(
            ev.steps[58].outcome,
            if previous {
                pair(1, 49)
            } else if responses[2] == R::Available {
                pair(0, 0)
            } else {
                pair(2, 0)
            }
        );
        assert_eq!(
            ev.steps[59].outcome,
            if responses[1] == R::Available {
                pair(1, 13)
            } else {
                pair(0, 0)
            }
        );
        assert!(ev.steps.last().unwrap().after.owners.is_empty());
        for (n, site) in [(0, 2), (1, 3), (2, 55)] {
            let partial = evaluate_tier(T::Slots256, &ops, &responses[..n]).unwrap();
            assert_eq!(partial.completion, Completion::MissingResponse { site });
            assert_eq!(partial.steps, ev.steps[..site]);
            assert_eq!(partial.allocations_consumed, n);
        }
    }
}

#[test]
fn tier256_bad_cap_or_four_positive_reserves_are_outside_profile() {
    for target in [1, 3, 129, 257, 512, u64::MAX] {
        let ops = [
            Op::Empty { owner: 0 },
            Op::Reserve { owner: 0, target },
            Op::Drop { owner: 0 },
        ];
        assert_eq!(
            evaluate_tier(T::Slots256, &ops, &[R::Denied]),
            Err(Error::OutsideProfile)
        );
    }
    let ops = [
        Op::Empty { owner: 0 },
        Op::Reserve {
            owner: 0,
            target: 2,
        },
        Op::Reserve {
            owner: 0,
            target: 4,
        },
        Op::Reserve {
            owner: 0,
            target: 128,
        },
        Op::Reserve {
            owner: 0,
            target: 256,
        },
        Op::Drop { owner: 0 },
    ];
    assert_eq!(
        evaluate_tier(T::Slots256, &ops, &[]),
        Err(Error::OutsideProfile)
    );
}

#[test]
fn tier256_reference_cannot_be_relabelled_at_decoder_gate() {
    use rable_semantics::heap_map_comparison::{Mismatch, compare_machine, compare_machine_tier};
    use rable_x86_model::{HeapMapMissingResponse, HeapMapModelRun};
    let ops = [
        Op::Empty { owner: 0 },
        Op::Reserve {
            owner: 0,
            target: 256,
        },
        Op::Drop { owner: 0 },
    ];
    let reference = evaluate_tier(T::Slots256, &ops, &[]).unwrap();
    // Deliberately fabricated wrong-tier record, not machine evidence. The
    // mismatch is checked before accepting any partial operation records.
    let wrong = HeapMapModelRun::MissingResponse(HeapMapMissingResponse {
        mode: rable_semantics::HeapMapMode::Map,
        tier: T::Slots64,
        site: 1,
        offset: 0,
        args: [1, 256, 0, 0],
        operations: vec![],
        allocations_consumed: 0,
        requested_bytes: 6144,
        owners: vec![],
        tables: vec![],
        mappings: vec![],
    });
    assert_eq!(
        compare_machine(&reference, &wrong).unwrap_err().mismatch,
        Mismatch::Tier
    );
    assert_eq!(
        compare_machine_tier(T::Slots256, &reference, &wrong)
            .unwrap_err()
            .mismatch,
        Mismatch::Tier
    );
}
