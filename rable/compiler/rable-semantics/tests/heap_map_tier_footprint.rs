//! Independent opt-in tier reference checks. No target object, allocator or
//! decoder execution. Literal slot order is calculated from mathematical
//! cyclic placement, not from either emitter or instruction observer.
use rable_semantics::{
    dynamic_map_reference::{Entry, Error},
    heap_map_comparison::{Mismatch, compare_machine, compare_machine_tier},
    heap_map_reference::{
        Completion, Event, HeapMapTier as T, Operation as Op, Outcome, evaluate, evaluate_tier,
        mappings, mappings_tier,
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

#[test]
fn tier16_is_explicit_with_exact_full_collision_growth() {
    let mut ops = vec![
        Op::Empty { owner: 0 },
        Op::Reserve {
            owner: 0,
            target: 8,
        },
    ];
    for i in 0..8 {
        ops.push(Op::Put {
            owner: 0,
            key: i * 16 + 15,
            value: i + 1,
        });
    }
    ops.extend([
        Op::Reserve {
            owner: 0,
            target: 16,
        },
        Op::Drop { owner: 0 },
    ]);
    assert_eq!(
        evaluate(&ops, &[R::Available, R::Available]),
        Err(Error::OutsideProfile)
    );
    let eval = evaluate_tier(T::Slots16, &ops, &[R::Available, R::Available]).unwrap();
    assert_eq!(eval.tier(), T::Slots16);
    let growth = &eval.steps[10];
    assert_eq!(
        growth.events.first(),
        Some(&Event::Allocate {
            bytes: 384,
            backing: Some(1)
        })
    );
    assert_eq!(
        growth.events.last(),
        Some(&Event::Release {
            bytes: 192,
            backing: 0
        })
    );
    // Zeroing 48 lanes, old reads 24, vacancy probes 1+...+8=36,
    // payload+tag writes 24. Plus the allocation/release events.
    assert_eq!(growth.events.len(), 134);
    let slots = &growth.after.owners[0].initialized;
    assert_eq!(slots[15], member(31, 2));
    for (i, slot) in slots[..6].iter().enumerate() {
        assert_eq!(*slot, member((i as u64 + 2) * 16 + 15, i as u64 + 3));
    }
    assert_eq!(slots[6], member(15, 1));
    assert!(slots[7..15].iter().all(|e| *e == Entry::default()));
    assert_eq!(mappings(&growth.after), Err(Error::OutsideProfile));
    assert_eq!(
        mappings_tier(T::Slots16, &growth.after).unwrap()[0]
            .bytes
            .len(),
        384
    );
    assert_eq!(eval.steps.last().unwrap().after.retired_backings, [0, 1]);
}

#[test]
fn tier64_worst_collision_rehash_and_independent_peer_every_schedule() {
    let mut ops = vec![
        Op::Empty { owner: 0 },
        Op::Empty { owner: 1 },
        Op::Reserve {
            owner: 0,
            target: 32,
        },
        Op::Reserve {
            owner: 1,
            target: 64,
        },
        Op::Put {
            owner: 1,
            key: u64::MAX,
            value: 13,
        },
    ];
    for i in 0..32 {
        ops.push(Op::Put {
            owner: 0,
            key: i * 64 + 63,
            value: i + 1,
        });
    }
    ops.extend([
        Op::Reserve {
            owner: 0,
            target: 64,
        },
        Op::Get { owner: 0, key: 63 },
        Op::Remove { owner: 0, key: 127 },
        Op::Put {
            owner: 0,
            key: 1983,
            value: 99,
        },
        Op::Get {
            owner: 1,
            key: u64::MAX,
        },
        Op::Drop { owner: 1 },
        Op::Drop { owner: 0 },
    ]);
    assert_eq!(
        evaluate_tier(T::Slots16, &ops, &[]),
        Err(Error::OutsideProfile)
    );
    for bits in 0..8 {
        let decisions: Vec<_> = (0..3)
            .map(|i| {
                if bits & (1 << i) == 0 {
                    R::Denied
                } else {
                    R::Available
                }
            })
            .collect();
        let eval = evaluate_tier(T::Slots64, &ops, &decisions).unwrap();
        assert_eq!(eval.completion, Completion::Finished);
        assert_eq!(eval.allocations_consumed, 3);
        let growth = &eval.steps[37];
        assert_eq!(growth.before.owners[1], growth.after.owners[1]);
        if decisions[2] == R::Denied {
            assert_eq!(growth.before, growth.after);
            assert_eq!(growth.outcome, pair(2, 0));
            assert_eq!(
                growth.events,
                [Event::Allocate {
                    bytes: 1536,
                    backing: None
                }]
            );
        } else {
            assert_eq!(growth.outcome, pair(1, 0));
            let map = &growth.after.owners[0];
            let id = map.backing.unwrap();
            assert_eq!(
                growth.events[0],
                Event::Allocate {
                    bytes: 1536,
                    backing: Some(id)
                }
            );
            for i in 0..192 {
                assert_eq!(
                    growth.events[i + 1],
                    Event::Lane {
                        backing: id,
                        offset: i as u64 * 8,
                        value: 0,
                        write: true
                    }
                );
            }
            if decisions[0] == R::Available {
                // Full old cap32 collided into a single home bucket. Rehash
                // scans ascending slots so key 127 arrives first, key 63 last.
                assert_eq!(growth.events.len(), 914);
                assert_eq!(
                    growth.events.last(),
                    Some(&Event::Release {
                        bytes: 768,
                        backing: 0
                    })
                );
                assert_eq!(map.initialized[63], member(127, 2));
                for (i, slot) in map.initialized[..30].iter().enumerate() {
                    assert_eq!(*slot, member((i as u64 + 2) * 64 + 63, i as u64 + 3));
                }
                assert_eq!(map.initialized[30], member(63, 1));
                assert!(
                    map.initialized[31..63]
                        .iter()
                        .all(|e| *e == Entry::default())
                );
            } else {
                assert_eq!(growth.events.len(), 193);
                assert!(map.initialized.iter().all(|e| *e == Entry::default()));
            }
        }
        let initial = decisions[0] == R::Available;
        assert_eq!(
            eval.steps[38].outcome,
            if initial { pair(1, 1) } else { pair(0, 0) }
        );
        assert_eq!(
            eval.steps[39].outcome,
            if initial { pair(1, 2) } else { pair(0, 0) }
        );
        assert_eq!(
            eval.steps[40].outcome,
            if initial {
                pair(1, 31)
            } else if decisions[2] == R::Available {
                pair(0, 0)
            } else {
                pair(2, 0)
            }
        );
        assert_eq!(
            eval.steps[41].outcome,
            if decisions[1] == R::Available {
                pair(1, 13)
            } else {
                pair(0, 0)
            }
        );
        assert!(eval.steps.last().unwrap().after.owners.is_empty());
        for n in 0..3 {
            let partial = evaluate_tier(T::Slots64, &ops, &decisions[..n]).unwrap();
            let site = [2, 3, 37][n];
            assert_eq!(partial.completion, Completion::MissingResponse { site });
            assert_eq!(partial.steps, eval.steps[..site]);
            assert_eq!(partial.allocations_consumed, n);
        }
    }
}

#[test]
fn wrong_tier_and_non_power_of_two_never_become_oom() {
    use rable_x86_model::{HeapMapMissingResponse, HeapMapModelRun};
    for target in [1, 3, 12, 65, 128, u64::MAX] {
        let ops = [
            Op::Empty { owner: 0 },
            Op::Reserve { owner: 0, target },
            Op::Drop { owner: 0 },
        ];
        assert_eq!(
            evaluate_tier(T::Slots64, &ops, &[R::Denied]),
            Err(Error::OutsideProfile)
        );
    }
    let ops = [
        Op::Empty { owner: 0 },
        Op::Reserve {
            owner: 0,
            target: 2,
        },
        Op::Drop { owner: 0 },
    ];
    let narrow = evaluate(&ops, &[]).unwrap();
    let wide = evaluate_tier(T::Slots64, &ops, &[]).unwrap();
    // Even a geometrically narrow request cannot relabel a wide evaluation
    // or a wide decoder result as the old tier. No trace authentication is
    // claimed for this deliberately fabricated mismatch record.
    let actual = HeapMapModelRun::MissingResponse(HeapMapMissingResponse {
        mode: rable_semantics::HeapMapMode::Map,
        tier: T::Slots64,
        site: 1,
        offset: 0,
        args: [1, 2, 0, 0],
        operations: vec![],
        allocations_consumed: 0,
        requested_bytes: 48,
        owners: vec![],
        tables: vec![],
        mappings: vec![],
    });
    let mut set_mode = actual.clone();
    let HeapMapModelRun::MissingResponse(ref mut set) = set_mode else {
        unreachable!()
    };
    set.mode = rable_semantics::HeapMapMode::Set;
    set.tier = T::Slots8;
    assert_eq!(
        compare_machine(&narrow, &set_mode).unwrap_err().mismatch,
        Mismatch::Tier
    );
    assert_eq!(
        compare_machine(&wide, &actual).unwrap_err().mismatch,
        Mismatch::Tier
    );
    assert_eq!(
        compare_machine_tier(T::Slots64, &narrow, &actual)
            .unwrap_err()
            .mismatch,
        Mismatch::Tier
    );
    assert_eq!(
        compare_machine_tier(T::Slots8, &narrow, &actual)
            .unwrap_err()
            .mismatch,
        Mismatch::Tier
    );
}
