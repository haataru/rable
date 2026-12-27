//! Literal expected set footprint and typed permission tests; no target
//! allocator, emitter, decoder or host execution.
use rable_mir::owned_sequence::LoanMode;
use rable_semantics::{
    dynamic_map_reference::Error as RawError,
    heap_map_reference::{Completion, Event},
    heap_set_footprint::{
        CollectionType as C, Error, Operation as Op, Outcome, ResultRole as Role, Scalar as S,
        ScalarKind as K, evaluate, mappings,
    },
    resource_reference::ReserveResponse as R,
    typed_map_reference as typed,
};

fn set(key: K) -> C {
    C::Set { key }
}
fn insert(status: u64) -> Outcome {
    Outcome::Result(Role::InsertStatus(status))
}
fn contains(present: bool) -> Outcome {
    Outcome::Result(Role::ContainsPresent(present))
}
fn removed(present: bool) -> Outcome {
    Outcome::Result(Role::RemovePresent(present))
}
fn lane(backing: u64, offset: u64, value: u64, write: bool) -> Event {
    Event::Lane {
        backing,
        offset,
        value,
        write,
    }
}

#[test]
fn duplicate_full_and_after_hole_are_exact_read_only_operations() {
    let ops = [
        Op::Empty { owner: 0 },
        Op::Reserve {
            owner: 0,
            target: 2,
        },
        Op::Insert {
            owner: 0,
            key: S::U8(3),
        },
        Op::Insert {
            owner: 0,
            key: S::U8(7),
        },
        Op::Insert {
            owner: 0,
            key: S::U8(3),
        },
        Op::Insert {
            owner: 0,
            key: S::U8(11),
        },
        Op::Remove {
            owner: 0,
            key: S::U8(3),
        },
        Op::Insert {
            owner: 0,
            key: S::U8(7),
        },
        Op::Contains {
            owner: 0,
            key: S::U8(3),
        },
        Op::Contains {
            owner: 0,
            key: S::U8(7),
        },
        Op::Drop { owner: 0 },
    ];
    let ev = evaluate(&[set(K::U8)], &ops, &[R::Available]).unwrap();
    assert_eq!(ev.steps[2].outcome, insert(0));
    assert_eq!(
        ev.steps[2].events,
        [
            lane(0, 0, 0, false),
            lane(0, 24, 0, false),
            lane(0, 24, 0, false),
            lane(0, 32, 3, true),
            lane(0, 40, 0, true),
            lane(0, 24, 1, true)
        ]
    );
    let duplicate = &ev.steps[4];
    assert_eq!(duplicate.outcome, insert(1));
    assert_eq!(duplicate.before, duplicate.after);
    assert_eq!(
        duplicate.events,
        [
            lane(0, 0, 1, false),
            lane(0, 8, 7, false),
            lane(0, 24, 1, false),
            lane(0, 32, 3, false),
            lane(0, 40, 0, false)
        ]
    );
    assert_eq!(ev.steps[5].outcome, insert(2));
    assert_eq!(ev.steps[5].before, ev.steps[5].after);
    assert_eq!(ev.steps[5].events.len(), 6);
    assert!(
        ev.steps[5]
            .events
            .iter()
            .all(|e| matches!(e, Event::Lane { write: false, .. }))
    );
    assert_eq!(ev.steps[6].outcome, removed(true));
    assert_eq!(ev.steps[6].events.last(), Some(&lane(0, 24, 0, true)));
    let stale = &ev.steps[6].after.owners[0].slots[1];
    assert!(!stale.occupied);
    assert_eq!(stale.key, S::U8(3));
    assert_eq!(stale.value, None);
    let bytes = &mappings(&ev.steps[6].after).unwrap()[0].bytes;
    assert_eq!(bytes[24..32], [0; 8]);
    assert_eq!(bytes[32..40], 3u64.to_le_bytes());
    assert_eq!(bytes[40..48], [0; 8]);
    let duplicate = &ev.steps[7];
    assert_eq!(duplicate.outcome, insert(1));
    assert_eq!(duplicate.before, duplicate.after);
    assert_eq!(
        duplicate.events,
        [
            lane(0, 0, 1, false),
            lane(0, 8, 7, false),
            lane(0, 24, 0, false),
            lane(0, 16, 0, false)
        ]
    );
    assert_eq!(ev.steps[8].outcome, contains(false));
    assert_eq!(ev.steps[9].outcome, contains(true));
    assert_eq!(Role::InsertStatus(1).scalar(), S::U64(1));
    assert_eq!(Role::ContainsPresent(true).scalar(), S::Bool(true));
    assert_eq!(Role::RemovePresent(true).wire(), [1, 0]);
    assert!(ev.steps.last().unwrap().after.owners.is_empty());
}

#[test]
fn all_allocation_histories_rehash_move_and_peer_stay_exact() {
    let catalog = [set(K::I16), set(K::U8), set(K::I16)];
    let ops = [
        Op::Empty { owner: 0 },
        Op::Empty { owner: 1 },
        Op::Reserve {
            owner: 0,
            target: 2,
        },
        Op::Reserve {
            owner: 1,
            target: 2,
        },
        Op::Insert {
            owner: 0,
            key: S::I16(-1),
        },
        Op::Insert {
            owner: 0,
            key: S::I16(1),
        },
        Op::Insert {
            owner: 1,
            key: S::U8(1),
        },
        Op::Insert {
            owner: 0,
            key: S::I16(-1),
        },
        Op::Remove {
            owner: 0,
            key: S::I16(-1),
        },
        Op::Insert {
            owner: 0,
            key: S::I16(1),
        },
        Op::Insert {
            owner: 0,
            key: S::I16(3),
        },
        Op::Reserve {
            owner: 0,
            target: 4,
        },
        Op::Move { source: 0, dest: 2 },
        Op::Contains {
            owner: 2,
            key: S::I16(3),
        },
        Op::Contains {
            owner: 1,
            key: S::U8(1),
        },
        Op::Drop { owner: 2 },
        Op::Drop { owner: 1 },
    ];
    for mask in 0..8 {
        let responses: Vec<_> = (0..3)
            .map(|i| {
                if mask & (1 << i) == 0 {
                    R::Denied
                } else {
                    R::Available
                }
            })
            .collect();
        let ev = evaluate(&catalog, &ops, &responses).unwrap();
        assert_eq!(ev.completion, Completion::Finished);
        assert_eq!(ev.allocations_consumed, 3);
        let initial = responses[0] == R::Available;
        assert_eq!(ev.steps[7].outcome, insert(if initial { 1 } else { 2 }));
        assert_eq!(ev.steps[7].before, ev.steps[7].after);
        assert_eq!(ev.steps[9].outcome, insert(if initial { 1 } else { 2 }));
        assert_eq!(ev.steps[9].before, ev.steps[9].after);
        let grow = &ev.steps[11];
        assert_eq!(grow.before.owners[1], grow.after.owners[1]);
        if responses[2] == R::Denied {
            assert_eq!(grow.before, grow.after);
            assert_eq!(
                grow.events,
                [Event::Allocate {
                    bytes: 96,
                    backing: None
                }]
            );
        } else {
            assert_eq!(grow.after.owners[0].slots.len(), 4);
            if initial {
                assert_eq!(
                    grow.events.last(),
                    Some(&Event::Release {
                        bytes: 48,
                        backing: 0
                    })
                );
                assert_eq!(grow.after.owners[0].slots[1].key, S::I16(1));
                assert_eq!(grow.after.owners[0].slots[3].key, S::I16(3));
                assert!(
                    grow.after.owners[0].slots[1].occupied
                        && grow.after.owners[0].slots[3].occupied
                );
            }
        }
        let moved = &ev.steps[12];
        let mut left = moved.before.owners[0].clone();
        left.place = 2;
        assert_eq!(moved.after.owners[1], left);
        assert_eq!(moved.before.witnesses, moved.after.witnesses);
        assert_eq!(ev.steps[13].outcome, contains(initial));
        assert_eq!(ev.steps[14].outcome, contains(responses[1] == R::Available));
        // Every slot is exactly three u64 words, and both live and stale
        // set payload words are zero throughout all success/failure rows.
        for step in &ev.steps {
            for mapping in mappings(&step.after).unwrap() {
                let (slots, remainder) = mapping.bytes.as_chunks::<24>();
                assert!(remainder.is_empty());
                assert!(slots.iter().all(|s| s[16..24] == [0; 8]));
            }
        }
        assert!(ev.steps.last().unwrap().after.owners.is_empty());
        for (n, site) in [(0, 2), (1, 3), (2, 11)] {
            let short = evaluate(&catalog, &ops, &responses[..n]).unwrap();
            assert_eq!(short.completion, Completion::MissingResponse { site });
            assert_eq!(short.steps, ev.steps[..site]);
            assert_eq!(short.allocations_consumed, n);
        }
    }
}

#[test]
fn wrong_type_same_word_and_public_map_witness_fail_before_prefix() {
    let ops = [
        Op::Empty { owner: 0 },
        Op::Reserve {
            owner: 0,
            target: 2,
        },
        Op::Insert {
            owner: 0,
            key: S::Bool(true),
        },
        Op::Drop { owner: 0 },
    ];
    assert!(matches!(
        evaluate(&[set(K::U8)], &ops, &[]),
        Err(Error::Typed(typed::Error::WrongScalar {
            expected: K::U8,
            actual: K::Bool
        }))
    ));
    assert_eq!(
        evaluate(
            &[C::Map {
                key: K::Bool,
                value: K::U64
            }],
            &ops,
            &[]
        ),
        Err(Error::WrongCollection)
    );
    let ops = [
        Op::Empty { owner: 0 },
        Op::Reserve {
            owner: 0,
            target: 2,
        },
        Op::Move { source: 0, dest: 1 },
        Op::Drop { owner: 1 },
    ];
    assert_eq!(
        evaluate(&[set(K::Bool), set(K::U8)], &ops, &[]),
        Err(Error::WrongCollection)
    );
    let ops = [
        Op::Empty { owner: 0 },
        Op::Reserve {
            owner: 0,
            target: 2,
        },
        Op::Insert {
            owner: 0,
            key: S::U8(1),
        },
        Op::Drop { owner: 0 },
    ];
    let ev = evaluate(&[set(K::U8)], &ops, &[R::Available]).unwrap();
    let mut invalid = ev.steps[2].after.clone();
    invalid.owners[0].slots[1].value = Some(S::U64(0));
    assert_eq!(mappings(&invalid), Err(Error::Invariant));
    let mut invalid = ev.steps[2].after.clone();
    invalid.owners[0].slots[1].key = S::Bool(true);
    assert!(matches!(
        mappings(&invalid),
        Err(Error::Typed(typed::Error::WrongScalar { .. }))
    ));
}

#[test]
fn set_duplicate_is_not_shared_write_authority_and_cursor_stays_typed() {
    let mut store = typed::Store::new(typed::Limits {
        table_slots: 8,
        live_and_temporary_slots: 24,
        owners: 2,
        loans: 2,
        generations: 32,
    })
    .unwrap();
    store.create(0, set(K::U8)).unwrap();
    store.try_reserve(0, 2, Some(R::Available)).unwrap();
    store.set_insert(0, S::U8(1)).unwrap();
    store.borrow(0, 1, LoanMode::Shared).unwrap();
    let frozen = store.snapshot().unwrap();
    assert_eq!(
        store.set_insert(1, S::U8(1)),
        Err(typed::Error::Store(RawError::Permission))
    );
    assert_eq!(store.snapshot().unwrap(), frozen);
    assert_eq!(
        store.set_contains(0, S::U8(1)),
        Err(typed::Error::Store(RawError::Permission))
    );
    let mut cursor = store.cursor(1).unwrap();
    assert_eq!(
        store.next(&mut cursor).unwrap(),
        Some(typed::Item::Set { key: S::U8(1) })
    );
    assert_eq!(store.next(&mut cursor).unwrap(), None);
    store.end_loan(1).unwrap();
    assert_eq!(
        store.next(&mut cursor),
        Err(typed::Error::Store(RawError::StaleCursor))
    );
    store.borrow(0, 2, LoanMode::Exclusive).unwrap();
    let before = store.snapshot().unwrap();
    assert_eq!(
        store.set_insert(2, S::U8(1)),
        Ok(typed::SetPut::AlreadyPresent)
    );
    assert_eq!(store.snapshot().unwrap(), before);
    store.end_loan(2).unwrap();
    store.drop_owner(0).unwrap();
    let after = store.snapshot().unwrap();
    assert!(after.owners.is_empty());
    assert_eq!(after.retired_owners, [0]);
    assert_eq!(after.witnesses, [(0, set(K::U8))]);
}
