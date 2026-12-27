//! Independent canonical typed-map bridge tests. The raw footprint is
//! mathematical; fabricated observations are negative tests only.
use rable_mir::heap_map_graph::{Field, Operation as G, ReturnValue, Site};
use rable_semantics::{
    heap_map_reference as raw,
    resource_reference::ReserveResponse as R,
    typed_heap_map_bridge::{
        BridgeError as E, CollectionType as C, HeapMapTier as T, ResultRole as L, Scalar as S,
        ScalarKind as K, TypedOperation as O, compare_typed_machine, evaluate_sites,
        evaluate_typed, operations_from_sites, validate_typed_projection,
    },
};

fn map(key: K, value: K) -> C {
    C::Map { key, value }
}
const CAT: [C; 3] = [
    C::Map {
        key: K::I16,
        value: K::Bool,
    },
    C::Map {
        key: K::U8,
        value: K::I16,
    },
    C::Map {
        key: K::I16,
        value: K::Bool,
    },
];
const ROLES: [L; 9] = [
    L::Reserve,
    L::Reserve,
    L::Put(K::Bool),
    L::Put(K::I16),
    L::Put(K::Bool),
    L::Lookup(K::Bool),
    L::Lookup(K::Bool),
    L::Reserve,
    L::Lookup(K::I16),
];
const OPS: [O; 14] = [
    O::Empty { owner: 0 },
    O::Empty { owner: 1 },
    O::Reserve {
        owner: 0,
        target: 2,
        dest: 0,
    },
    O::Reserve {
        owner: 1,
        target: 2,
        dest: 1,
    },
    O::Put {
        owner: 0,
        key: S::I16(-1),
        value: S::Bool(true),
        dest: 2,
    },
    O::Put {
        owner: 1,
        key: S::U8(1),
        value: S::I16(-1),
        dest: 3,
    },
    O::Put {
        owner: 0,
        key: S::I16(-1),
        value: S::Bool(false),
        dest: 4,
    },
    O::Remove {
        owner: 0,
        key: S::I16(-1),
        dest: 5,
    },
    O::Get {
        owner: 0,
        key: S::I16(-1),
        dest: 6,
    },
    O::Move { source: 0, dest: 2 },
    O::Reserve {
        owner: 2,
        target: 4,
        dest: 7,
    },
    O::Get {
        owner: 1,
        key: S::U8(1),
        dest: 8,
    },
    O::Drop { owner: 2 },
    O::Drop { owner: 1 },
];
fn site(operation: G) -> Site {
    Site {
        span: Default::default(),
        operation,
    }
}
fn raw_sites() -> Vec<Site> {
    [
        G::Empty { owner: 0 },
        G::Empty { owner: 1 },
        G::Reserve {
            owner: 0,
            target: 2,
            dest: 0,
        },
        G::Reserve {
            owner: 1,
            target: 2,
            dest: 1,
        },
        G::Put {
            owner: 0,
            key: 65_535,
            value: 1,
            dest: 2,
        },
        G::Put {
            owner: 1,
            key: 1,
            value: 65_535,
            dest: 3,
        },
        G::Put {
            owner: 0,
            key: 65_535,
            value: 0,
            dest: 4,
        },
        G::Remove {
            owner: 0,
            key: 65_535,
            dest: 5,
        },
        G::Get {
            owner: 0,
            key: 65_535,
            dest: 6,
        },
        G::Move { source: 0, dest: 2 },
        G::Reserve {
            owner: 2,
            target: 4,
            dest: 7,
        },
        G::Get {
            owner: 1,
            key: 1,
            dest: 8,
        },
        G::Drop { owner: 2 },
        G::Drop { owner: 1 },
    ]
    .map(site)
    .to_vec()
}

#[test]
fn exact_typed_bridge_matches_every_full_and_short_allocation_history() {
    assert_eq!(operations_from_sites(&CAT, &raw_sites()).unwrap(), OPS);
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
        let eval = evaluate_typed(T::Slots8, &CAT, &ROLES, &OPS, &responses).unwrap();
        assert_eq!(
            eval,
            evaluate_sites(T::Slots8, &CAT, &ROLES, &raw_sites(), &responses).unwrap()
        );
        assert_eq!(eval.raw().completion, raw::Completion::Finished);
        assert_eq!(eval.raw().allocations_consumed, 3);
        let left = responses[0] == R::Available;
        let peer = responses[1] == R::Available;
        let replaced = eval.steps()[6].result.unwrap().1;
        assert_eq!(replaced.role, L::Put(K::Bool));
        assert_eq!(
            replaced.previous_or_found(),
            if left { Some(S::Bool(true)) } else { None }
        );
        let removed = eval.steps()[7].result.unwrap().1;
        assert_eq!(removed.value, Some(S::Bool(false)));
        assert_eq!(
            removed.previous_or_found(),
            if left { Some(S::Bool(false)) } else { None }
        );
        assert_eq!(eval.steps()[8].result.unwrap().1.previous_or_found(), None);
        if left {
            let stale = &eval.steps()[7].after.owners[0].slots[1];
            assert!(!stale.occupied);
            assert_eq!(stale.key, S::I16(-1));
            assert_eq!(stale.value, Some(S::Bool(false)));
        }
        let moved = &eval.steps()[9];
        let mut old = moved.before.owners[0].clone();
        old.place = 2;
        assert_eq!(moved.after.owners[1], old);
        assert_eq!(moved.after.owners[0], moved.before.owners[1]);
        assert_eq!(moved.before.witnesses, moved.after.witnesses);
        let result = ReturnValue::Field {
            result: 8,
            field: Field::Value,
        };
        assert_eq!(
            eval.return_scalar(result, K::I16),
            Ok(if peer { S::I16(-1) } else { S::I16(0) })
        );
        assert_eq!(
            eval.return_scalar(
                ReturnValue::Field {
                    result: 8,
                    field: Field::Status
                },
                K::U64
            ),
            Ok(S::U64(u64::from(peer)))
        );
        assert_eq!(
            eval.return_scalar(result, K::U64),
            Err(E::WrongScalar {
                expected: K::U64,
                actual: K::I16
            })
        );
        assert_eq!(
            eval.return_scalar(
                ReturnValue::Field {
                    result: 0,
                    field: Field::Value
                },
                K::U64
            ),
            Err(E::ResultRole)
        );
        let last = &eval.steps()[13].after;
        assert!(last.owners.is_empty());
        assert_eq!(last.retired_owners, [0, 1]);
        assert_eq!(last.witnesses, [(0, CAT[0]), (1, CAT[1])]);
        for (n, site) in [(0, 2), (1, 3), (2, 10)] {
            let short = evaluate_typed(T::Slots8, &CAT, &ROLES, &OPS, &responses[..n]).unwrap();
            assert_eq!(
                short.raw().completion,
                raw::Completion::MissingResponse { site }
            );
            assert_eq!(short.steps(), &eval.steps()[..site]);
            assert_eq!(short.return_scalar(result, K::I16), Err(E::Completion));
        }
    }
}

#[test]
fn cross_kind_same_word_and_result_role_authority_are_not_erased() {
    let mut ops = OPS;
    ops[5] = O::Put {
        owner: 1,
        key: S::Bool(true),
        value: S::I16(-1),
        dest: 3,
    };
    assert_eq!(
        evaluate_typed(T::Slots8, &CAT, &ROLES, &ops, &[]),
        Err(E::WrongScalar {
            expected: K::U8,
            actual: K::Bool
        })
    );
    let mut ops = OPS;
    ops[4] = O::Put {
        owner: 0,
        key: S::I16(-1),
        value: S::U8(1),
        dest: 2,
    };
    assert_eq!(
        evaluate_typed(T::Slots8, &CAT, &ROLES, &ops, &[]),
        Err(E::WrongScalar {
            expected: K::Bool,
            actual: K::U8
        })
    );
    let mut catalog = CAT;
    catalog[2] = map(K::U64, K::Bool);
    assert_eq!(
        evaluate_typed(T::Slots8, &catalog, &ROLES, &OPS, &[]),
        Err(E::WrongCollection)
    );
    let mut roles = ROLES;
    roles[3] = L::Put(K::U64);
    assert_eq!(
        evaluate_typed(T::Slots8, &CAT, &roles, &OPS, &[]),
        Err(E::ResultRole)
    );
    let mut ops = OPS;
    ops[6] = O::Put {
        owner: 0,
        key: S::I16(-1),
        value: S::Bool(false),
        dest: 2,
    };
    assert_eq!(
        evaluate_typed(T::Slots8, &CAT, &ROLES, &ops, &[]),
        Err(E::ResultRole)
    );
    let mut ops = OPS;
    ops[9] = O::Move { source: 0, dest: 1 };
    assert_eq!(
        evaluate_typed(T::Slots8, &CAT, &ROLES, &ops, &[]),
        Err(E::WrongCollection)
    );
    let mut catalog = CAT;
    catalog[0] = C::Set { key: K::I16 };
    assert_eq!(
        evaluate_typed(T::Slots8, &catalog, &ROLES, &OPS, &[]),
        Err(E::WrongCollection)
    );
}

#[test]
fn raw_source_words_reject_truncation_and_sign_extension() {
    for (catalog, key, value, kind, bits) in [
        (map(K::Bool, K::U64), 2, 0, K::Bool, 2),
        (map(K::U8, K::I16), 256, 0, K::U8, 256),
        (map(K::I16, K::U8), u64::MAX, 0, K::I16, u64::MAX),
        (map(K::I16, K::Bool), 65_535, 2, K::Bool, 2),
        (map(K::Bool, K::U8), 1, 256, K::U8, 256),
        (map(K::U8, K::I16), 1, u64::MAX, K::I16, u64::MAX),
    ] {
        assert_eq!(
            operations_from_sites(
                &[catalog],
                &[site(G::Put {
                    owner: 0,
                    key,
                    value,
                    dest: 0
                })]
            ),
            Err(E::Noncanonical { kind, bits })
        );
    }
    assert_eq!(
        operations_from_sites(
            &[map(K::I16, K::U8)],
            &[site(G::Put {
                owner: 0,
                key: 32_768,
                value: 255,
                dest: 0
            })]
        )
        .unwrap(),
        [O::Put {
            owner: 0,
            key: S::I16(i16::MIN),
            value: S::U8(255),
            dest: 0
        }]
    );
}

#[test]
fn raw_snapshot_alias_stale_lanes_and_result_words_are_independently_rejected() {
    let responses = [R::Available; 3];
    let eval = evaluate_typed(T::Slots8, &CAT, &ROLES, &OPS, &responses).unwrap();
    let check = |raw: &raw::Evaluation| {
        validate_typed_projection(T::Slots8, &CAT, &ROLES, &OPS, &responses, raw).map(|_| ())
    };
    assert_eq!(check(eval.raw()), Ok(()));
    let mut corrupt = eval.raw().clone();
    corrupt.steps[5].after.owners[1].identity = corrupt.steps[5].after.owners[0].identity;
    assert_eq!(check(&corrupt), Err(E::RawState));
    let mut corrupt = eval.raw().clone();
    corrupt.steps[7].after.owners[0].initialized[1].key = u64::MAX;
    assert_eq!(
        check(&corrupt),
        Err(E::Noncanonical {
            kind: K::I16,
            bits: u64::MAX
        })
    );
    let mut corrupt = eval.raw().clone();
    corrupt.steps[7].after.owners[0].initialized[1].value = 2;
    assert_eq!(
        check(&corrupt),
        Err(E::Noncanonical {
            kind: K::Bool,
            bits: 2
        })
    );
    let mut corrupt = eval.raw().clone();
    corrupt.steps[7].after.owners[0].initialized[1].value = 1; // canonical but wrong stale value
    assert_eq!(check(&corrupt), Err(E::RawState));
    let mut corrupt = eval.raw().clone();
    corrupt.steps[5].after.owners[1].initialized[1].key = 256;
    assert_eq!(
        check(&corrupt),
        Err(E::Noncanonical {
            kind: K::U8,
            bits: 256
        })
    );
    let mut corrupt = eval.raw().clone();
    corrupt.steps[11].outcome = raw::Outcome::Pair {
        status: 1,
        value: u64::MAX,
    };
    assert_eq!(
        check(&corrupt),
        Err(E::Noncanonical {
            kind: K::I16,
            bits: u64::MAX
        })
    );
    let mut corrupt = eval.raw().clone();
    corrupt.steps[8].outcome = raw::Outcome::Pair {
        status: 0,
        value: 1,
    };
    assert_eq!(check(&corrupt), Err(E::RawResult));
    let mut corrupt = eval.raw().clone();
    corrupt.steps[2].outcome = raw::Outcome::Pair {
        status: 1,
        value: 1,
    }; // reserve has no payload
    assert_eq!(check(&corrupt), Err(E::RawResult));
}

#[test]
fn typed_machine_comparison_does_not_skip_the_raw_tier_gate() {
    use rable_semantics::heap_map_comparison::Mismatch;
    use rable_x86_model::{HeapMapMissingResponse, HeapMapModelRun};
    for tier in [T::Slots256, T::Slots4096] {
        assert!(matches!(
            evaluate_typed(tier, &CAT, &ROLES, &OPS, &[]),
            Err(E::Raw(
                rable_semantics::dynamic_map_reference::Error::OutsideProfile
            ))
        ));
    }
    let eval = evaluate_typed(T::Slots8, &CAT, &ROLES, &OPS, &[]).unwrap();
    let bad = HeapMapModelRun::MissingResponse(HeapMapMissingResponse {
        mode: rable_semantics::HeapMapMode::Map,
        tier: T::Slots16,
        site: 2,
        offset: 0,
        args: [1, 2, 0, 0],
        operations: vec![],
        allocations_consumed: 0,
        requested_bytes: 48,
        owners: vec![],
        tables: vec![],
        mappings: vec![],
    });
    assert!(
        matches!(compare_typed_machine(&eval,&bad),Err(E::Machine(e)) if e.mismatch==Mismatch::Tier)
    );
}
