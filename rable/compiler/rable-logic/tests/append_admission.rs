use rable_logic::{ByteBufferError as E, verify_byte_buffer_multi};
use rable_mir::byte_buffer::{Block, BufferFunction, Exit, LocalType as T, Op, Operand as V};

const ALLOWED: &[Option<V>] = &[Some(V::U8(0)), Some(V::U8(2))];
fn block(ops: Vec<Op>, exit: Exit) -> Block {
    Block { ops, exit }
}
fn branch(v: usize, t: usize, f: usize) -> Exit {
    Exit::Branch {
        condition: V::Local(v),
        then_block: t,
        else_block: f,
    }
}
fn ret(n: u8) -> Exit {
    Exit::Return(Some(V::U8(n)))
}
fn reserve(owner: usize, cap: u64, success: usize) -> Op {
    Op::ReserveTo {
        owner,
        capacity: V::U64(cap),
        success,
    }
}
fn push(owner: usize, byte: u8, success: usize) -> Op {
    Op::Push {
        owner,
        byte: V::U8(byte),
        success,
    }
}
fn eq(dest: usize, left: V, right: V) -> Op {
    Op::Eq { dest, left, right }
}
fn cleanup() -> Vec<Op> {
    (0..3).map(|owner| Op::Drop { owner }).collect()
}

fn fixture(dst_capacity: u64, text: bool) -> BufferFunction {
    // Owners 0 and 1 participating in append. Owner 2 remains raw and
    // must keep its distinct byte on every feasible operation outcome.
    // 3..5 reservation statuses, 6 append/comparison status, 7 byte,8 len.
    let mut locals = vec![T::Owner; 3];
    locals.extend([T::Bool, T::Bool, T::Bool, T::Bool, T::U8, T::U64]);
    let initial = vec![
        Op::Empty { owner: 0 },
        Op::Empty { owner: 1 },
        Op::Empty { owner: 2 },
        reserve(0, dst_capacity, 3),
        reserve(1, 1, 4),
        reserve(2, 1, 5),
        push(0, b'a', 6),
        push(1, b'b', 6),
        push(2, b'c', 6),
    ];
    let mut append = Vec::new();
    if text {
        append.extend([Op::IntoText { owner: 0 }, Op::IntoText { owner: 1 }]);
    }
    append.push(Op::AppendOwner {
        dst: 0,
        src: 1,
        success: 6,
    });
    BufferFunction {
        locals,
        params: vec![],
        return_type: Some(T::U8),
        entry: 0,
        blocks: vec![
            block(initial, branch(3, 1, 11)),
            block(vec![], branch(4, 2, 11)),
            block(vec![], branch(5, 3, 11)),
            block(append, branch(6, 4, 5)),
            block(
                vec![
                    Op::At {
                        owner: 0,
                        index: V::U64(1),
                        dest: 7,
                    },
                    eq(6, V::Local(7), V::U8(b'b')),
                ],
                branch(6, 6, 10),
            ),
            block(
                vec![Op::Len { owner: 0, dest: 8 }, eq(6, V::Local(8), V::U64(1))],
                branch(6, 6, 10),
            ),
            block(
                vec![
                    Op::At {
                        owner: 0,
                        index: V::U64(0),
                        dest: 7,
                    },
                    eq(6, V::Local(7), V::U8(b'a')),
                ],
                branch(6, 7, 10),
            ),
            block(
                vec![
                    Op::At {
                        owner: 1,
                        index: V::U64(0),
                        dest: 7,
                    },
                    eq(6, V::Local(7), V::U8(b'b')),
                ],
                branch(6, 8, 10),
            ),
            block(
                vec![
                    Op::At {
                        owner: 2,
                        index: V::U64(0),
                        dest: 7,
                    },
                    eq(6, V::Local(7), V::U8(b'c')),
                ],
                branch(6, 9, 10),
            ),
            block(cleanup(), ret(0)),
            block(cleanup(), ret(99)),
            // All reservations were attempted; an initial denial bypassed
            // append. These owners remain Bytes and cannot join with Text.
            block(cleanup(), ret(2)),
        ],
    }
}

#[test]
fn append_growth_forks_exact_success_and_denial_while_fit_is_infallible() {
    for text in [false, true] {
        let fit = fixture(2, text);
        let proof = verify_byte_buffer_multi(&fit, ALLOWED).unwrap();
        assert_eq!(proof.normal_paths(), 8);
        let reference =
            rable_semantics::byte_buffer_cfg::explore_closed_multi(&fit, 65_536).unwrap();
        proof.check_reference_observations(&reference).unwrap();
        let grow = fixture(1, text);
        let proof = verify_byte_buffer_multi(&grow, ALLOWED).unwrap();
        assert_eq!(proof.normal_paths(), 9);
        let reference =
            rable_semantics::byte_buffer_cfg::explore_closed_multi(&grow, 65_536).unwrap();
        proof.check_reference_observations(&reference).unwrap();
        // Falsifying the failure branch must be detected for growth.
        // The entirely same branch remains impossible when capacity fits.
        let mut wrong = grow;
        wrong.blocks[5].ops[1] = eq(6, V::Local(8), V::U64(2));
        assert!(matches!(
            verify_byte_buffer_multi(&wrong, ALLOWED),
            Err(E::UnexpectedReturn {
                actual: Some(V::U8(99)),
                ..
            })
        ));
        let mut irrelevant = fit;
        irrelevant.blocks[5].ops[1] = eq(6, V::Local(8), V::U64(2));
        assert!(verify_byte_buffer_multi(&irrelevant, ALLOWED).is_ok());
    }
}

#[test]
fn append_does_not_replace_destination_prefix_or_source_and_peer_contents() {
    for i in [4, 6, 7, 8] {
        let mut f = fixture(1, true);
        f.blocks[i].ops[1] = eq(6, V::Local(7), V::U8(0xff));
        assert!(matches!(
            verify_byte_buffer_multi(&f, ALLOWED),
            Err(E::UnexpectedReturn {
                actual: Some(V::U8(99)),
                ..
            })
        ));
    }
}

#[test]
fn empty_source_is_true_without_allocating_or_changing_capacity() {
    for text in [false, true] {
        let mut first = vec![
            Op::Empty { owner: 0 },
            Op::Empty { owner: 1 },
            reserve(0, 1, 2),
            push(0, b'a', 3),
        ];
        if text {
            first.extend([Op::IntoText { owner: 0 }, Op::IntoText { owner: 1 }]);
        }
        first.push(Op::AppendOwner {
            dst: 0,
            src: 1,
            success: 3,
        });
        let drops = vec![Op::Drop { owner: 0 }, Op::Drop { owner: 1 }];
        let f = BufferFunction {
            locals: vec![T::Owner, T::Owner, T::Bool, T::Bool, T::U64, T::U8],
            params: vec![],
            return_type: Some(T::U8),
            entry: 0,
            blocks: vec![
                block(first, branch(3, 1, 5)),
                block(vec![], branch(2, 2, 3)),
                block(
                    vec![
                        Op::At {
                            owner: 0,
                            index: V::U64(0),
                            dest: 5,
                        },
                        eq(3, V::Local(5), V::U8(b'a')),
                    ],
                    branch(3, 4, 5),
                ),
                block(
                    vec![Op::Len { owner: 0, dest: 4 }, eq(3, V::Local(4), V::U64(0))],
                    branch(3, 4, 5),
                ),
                block(drops.clone(), ret(0)),
                block(drops, ret(99)),
            ],
        };
        let proof = verify_byte_buffer_multi(&f, &[Some(V::U8(0))]).unwrap();
        assert_eq!(proof.normal_paths(), 2);
        let reference = rable_semantics::byte_buffer_cfg::explore_closed_multi(&f, 65_536).unwrap();
        proof.check_reference_observations(&reference).unwrap();
    }
}

#[test]
fn self_append_wrong_kind_and_dead_source_get_no_proof() {
    let mut f = fixture(1, false);
    f.blocks[3].ops[0] = Op::AppendOwner {
        dst: 0,
        src: 0,
        success: 6,
    };
    assert!(matches!(
        verify_byte_buffer_multi(&f, ALLOWED),
        Err(E::Structural(_))
    ));
    f = fixture(1, true);
    f.blocks[3].ops.remove(1);
    assert!(matches!(
        verify_byte_buffer_multi(&f, ALLOWED),
        Err(E::Structural(_))
    ));
    f = fixture(1, false);
    f.blocks[3].ops.insert(0, Op::Drop { owner: 1 });
    assert!(matches!(
        verify_byte_buffer_multi(&f, ALLOWED),
        Err(E::Structural(_))
    ));
}

#[test]
fn append_byte_work_is_charged_before_repeated_copying() {
    let mut ops = vec![
        Op::Empty { owner: 0 },
        Op::Empty { owner: 1 },
        reserve(0, 100_000, 2),
        reserve(1, 500, 3),
    ];
    for _ in 0..500 {
        ops.push(push(1, b'a', 4));
    }
    let mut many = Vec::new();
    for _ in 0..150 {
        many.push(Op::AppendOwner {
            dst: 0,
            src: 1,
            success: 4,
        });
    }
    let drops = vec![Op::Drop { owner: 0 }, Op::Drop { owner: 1 }];
    let f = BufferFunction {
        locals: vec![T::Owner, T::Owner, T::Bool, T::Bool, T::Bool],
        params: vec![],
        return_type: Some(T::U8),
        entry: 0,
        blocks: vec![
            block(ops, branch(2, 1, 3)),
            block(vec![], branch(3, 2, 3)),
            block(many, Exit::Goto(3)),
            block(drops, ret(0)),
        ],
    };
    assert!(matches!(
        verify_byte_buffer_multi(&f, &[Some(V::U8(0))]),
        Err(E::ResourceLimit)
    ));
}

#[test]
fn text_append_joins_complete_multibyte_scalars_and_retains_validity() {
    // Two, three and four byte scalars, preserving exact bytes through
    // growth and reverse conversion. Denied initial reservations bypass
    // the append so each normal success assertion has a complete prefix.
    let mut init = vec![
        Op::Empty { owner: 0 },
        Op::Empty { owner: 1 },
        reserve(0, 4, 2),
        reserve(1, 5, 3),
    ];
    for b in [0xf0, 0x9f, 0x98, 0x80] {
        init.push(push(0, b, 4));
    }
    for b in [0xc2, 0xa2, 0xe2, 0x82, 0xac] {
        init.push(push(1, b, 4));
    }
    let drops = vec![Op::Drop { owner: 0 }, Op::Drop { owner: 1 }];
    let f = BufferFunction {
        locals: vec![T::Owner, T::Owner, T::Bool, T::Bool, T::Bool, T::U64, T::U8],
        params: vec![],
        return_type: Some(T::U8),
        entry: 0,
        blocks: vec![
            block(init, branch(2, 1, 7)),
            block(vec![], branch(3, 2, 7)),
            block(
                vec![
                    Op::IntoText { owner: 0 },
                    Op::IntoText { owner: 1 },
                    Op::AppendOwner {
                        dst: 0,
                        src: 1,
                        success: 4,
                    },
                ],
                branch(4, 3, 6),
            ),
            block(
                vec![Op::Len { owner: 0, dest: 5 }, eq(4, V::Local(5), V::U64(9))],
                branch(4, 4, 8),
            ),
            block(
                vec![
                    Op::At {
                        owner: 0,
                        index: V::U64(4),
                        dest: 6,
                    },
                    eq(4, V::Local(6), V::U8(0xc2)),
                ],
                branch(4, 5, 8),
            ),
            block(
                vec![
                    Op::At {
                        owner: 0,
                        index: V::U64(8),
                        dest: 6,
                    },
                    eq(4, V::Local(6), V::U8(0xac)),
                ],
                branch(4, 6, 8),
            ),
            block(
                vec![
                    Op::IntoBytes { owner: 0 },
                    Op::Utf8Valid { owner: 0, dest: 4 },
                ],
                branch(4, 9, 10),
            ),
            block(drops.clone(), ret(2)),
            block(drops.clone(), ret(99)),
            block(drops.clone(), ret(0)),
            block(drops, ret(99)),
        ],
    };
    let proof = verify_byte_buffer_multi(&f, ALLOWED).unwrap();
    assert_eq!(proof.normal_paths(), 5);
    let reference = rable_semantics::byte_buffer_cfg::explore_closed_multi(&f, 65_536).unwrap();
    proof.check_reference_observations(&reference).unwrap();
}
#[test]
fn append_growth_sets_exact_capacity_not_a_geometric_reservation() {
    let drops = vec![Op::Drop { owner: 0 }, Op::Drop { owner: 1 }];
    let f = BufferFunction {
        locals: vec![T::Owner, T::Owner, T::Bool, T::Bool, T::Bool],
        params: vec![],
        return_type: Some(T::U8),
        entry: 0,
        blocks: vec![
            block(
                vec![
                    Op::Empty { owner: 0 },
                    Op::Empty { owner: 1 },
                    reserve(0, 1, 2),
                    reserve(1, 1, 3),
                    push(0, b'a', 4),
                    push(1, b'b', 4),
                ],
                branch(2, 1, 5),
            ),
            block(vec![], branch(3, 2, 5)),
            block(
                vec![Op::AppendOwner {
                    dst: 0,
                    src: 1,
                    success: 4,
                }],
                branch(4, 3, 5),
            ),
            block(
                vec![Op::AppendOwner {
                    dst: 0,
                    src: 1,
                    success: 4,
                }],
                branch(4, 4, 5),
            ),
            block(drops.clone(), ret(0)),
            block(drops, ret(2)),
        ],
    };
    // Three initial reservation-denial combinations, first append denied,
    // second append denied, and both appends accepted. A geometric growth
    // of capacity from 1 to 4 would incorrectly suppress the last fork.
    let proof = verify_byte_buffer_multi(&f, ALLOWED).unwrap();
    assert_eq!(proof.normal_paths(), 6);
    let reference = rable_semantics::byte_buffer_cfg::explore_closed_multi(&f, 65_536).unwrap();
    proof.check_reference_observations(&reference).unwrap();
}
