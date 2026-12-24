use rable_logic::{ByteBufferError as E, verify_byte_buffer, verify_byte_buffer_multi};
use rable_mir::byte_buffer::{Block, BufferFunction, Exit, LocalType as T, Op, Operand as V};

const OK: &[Option<V>] = &[Some(V::U8(0))];
fn block(ops: Vec<Op>, exit: Exit) -> Block {
    Block { ops, exit }
}
fn ret(n: u8) -> Exit {
    Exit::Return(Some(V::U8(n)))
}
fn branch(v: usize, t: usize, f: usize) -> Exit {
    Exit::Branch {
        condition: V::Local(v),
        then_block: t,
        else_block: f,
    }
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

fn convert(seq: &[u8]) -> BufferFunction {
    let mut ops = vec![Op::Empty { owner: 0 }, reserve(0, 8, 1)];
    for byte in seq {
        ops.push(push(0, *byte, 2));
    }
    ops.extend([Op::IntoText { owner: 0 }, Op::Drop { owner: 0 }]);
    BufferFunction {
        locals: vec![T::Owner, T::Bool, T::Bool],
        params: vec![],
        return_type: Some(T::U8),
        entry: 0,
        blocks: vec![block(ops, ret(0))],
    }
}

#[test]
fn conversion_without_a_prior_query_proves_exact_prefix_on_each_path() {
    for seq in [&[][..], &[0], &[0xc2, 0xa2], &[0xf4, 0x8f, 0xbf, 0xbf]] {
        let f = convert(seq);
        let token = verify_byte_buffer(&f, OK).unwrap();
        assert_eq!(token.normal_paths(), 2);
        let reference = rable_semantics::byte_buffer_cfg::explore_closed_multi(&f, 65_536).unwrap();
        token.check_reference_observations(&reference).unwrap();
    }
    for seq in [
        &[0x80][..],
        &[0xc0, 0x80],
        &[0xed, 0xa0, 0x80],
        &[0xe2, 0x82],
        &[0xf4, 0x90, 0x80, 0x80],
    ] {
        let f = convert(seq);
        assert!(
            matches!(verify_byte_buffer(&f,OK),Err(E::InvalidUtf8{owner:0,block:0,op}) if op==seq.len()+2),
            "{seq:x?}"
        );
    }
    let empty = BufferFunction {
        locals: vec![T::Owner],
        params: vec![],
        return_type: Some(T::U8),
        entry: 0,
        blocks: vec![block(
            vec![
                Op::Empty { owner: 0 },
                Op::IntoText { owner: 0 },
                Op::Drop { owner: 0 },
            ],
            ret(0),
        )],
    };
    assert_eq!(verify_byte_buffer(&empty, OK).unwrap().normal_paths(), 1);
}

#[test]
fn checking_then_mutating_does_not_authorize_invalid_conversion() {
    let mut f = convert(&[0x80]);
    f.blocks[0]
        .ops
        .insert(2, Op::Utf8Valid { owner: 0, dest: 2 });
    // Both paths start with valid empty bytes. A successful reservation and
    // raw push subsequently invalidate that fact; the retag must recheck.
    assert!(matches!(
        verify_byte_buffer(&f, OK),
        Err(E::InvalidUtf8 { owner: 0, .. })
    ));
}

#[test]
fn conditional_conversion_is_admitted_only_for_its_feasible_valid_branch() {
    let mut f = convert(&[0x80]);
    f.blocks[0].ops.truncate(3);
    f.blocks[0].ops.push(Op::Utf8Valid { owner: 0, dest: 2 });
    f.blocks[0].exit = branch(2, 1, 2);
    f.blocks.extend([
        block(
            vec![Op::IntoText { owner: 0 }, Op::Drop { owner: 0 }],
            ret(0),
        ),
        block(vec![Op::Drop { owner: 0 }], ret(1)),
    ]);
    let allowed = [Some(V::U8(0)), Some(V::U8(1))];
    let proof = verify_byte_buffer(&f, &allowed).unwrap();
    assert_eq!(proof.normal_paths(), 2);
    assert_eq!(proof.observed_returns().len(), 2);
    let reference = rable_semantics::byte_buffer_cfg::explore_closed_multi(&f, 65_536).unwrap();
    proof.check_reference_observations(&reference).unwrap();
    // Taking the false UTF-8 branch into conversion must refute it.
    f.blocks[2].ops.insert(0, Op::IntoText { owner: 0 });
    assert!(matches!(
        verify_byte_buffer(&f, &allowed),
        Err(E::InvalidUtf8 {
            owner: 0,
            block: 2,
            ..
        })
    ));
}

#[test]
fn text_is_readable_and_droppable_but_not_raw_mutable() {
    let mut f = convert(&[0x41]);
    f.blocks[0].ops.insert(4, reserve(0, 10, 2));
    assert!(matches!(verify_byte_buffer(&f, OK), Err(E::Structural(_))));
    f = convert(&[0x41]);
    f.blocks[0].ops.insert(4, push(0, 0x80, 2));
    assert!(matches!(verify_byte_buffer(&f, OK), Err(E::Structural(_))));
    f = convert(&[]);
    f.blocks[0]
        .ops
        .insert(3, Op::Utf8Valid { owner: 0, dest: 2 });
    assert!(matches!(verify_byte_buffer(&f, OK), Err(E::Structural(_))));
    f = convert(&[]);
    f.blocks[0].ops.insert(2, Op::IntoBytes { owner: 0 });
    assert!(matches!(verify_byte_buffer(&f, OK), Err(E::Structural(_))));
}

#[test]
fn two_owners_and_roundtrip_keep_exact_identity_bytes_capacity_and_peers() {
    let mut f = BufferFunction {
        locals: vec![T::Owner, T::Owner, T::Bool, T::Bool, T::Bool, T::U8, T::U64],
        params: vec![],
        return_type: Some(T::U8),
        entry: 0,
        blocks: vec![
            block(
                vec![
                    Op::Empty { owner: 0 },
                    Op::Empty { owner: 1 },
                    reserve(0, 4, 2),
                    reserve(1, 1, 3),
                    push(0, 0xc2, 4),
                    push(0, 0xa2, 4),
                    push(1, 0x55, 4),
                    Op::IntoText { owner: 0 },
                    Op::IntoText { owner: 1 },
                ],
                branch(2, 1, 2),
            ),
            // Reading Text is a byte observation, not code point indexing.
            block(
                vec![
                    Op::At {
                        owner: 0,
                        index: V::U64(1),
                        dest: 5,
                    },
                    Op::Eq {
                        dest: 4,
                        left: V::Local(5),
                        right: V::U8(0xa2),
                    },
                ],
                branch(4, 3, 7),
            ),
            block(
                vec![
                    Op::Len { owner: 0, dest: 6 },
                    Op::Eq {
                        dest: 4,
                        left: V::Local(6),
                        right: V::U64(0),
                    },
                ],
                branch(4, 3, 7),
            ),
            // Roundtrip only owner 0. Existing capacity allows ASCII push
            // exactly if its earlier reservation succeeded. Owner1 remains Text.
            block(
                vec![
                    Op::IntoBytes { owner: 0 },
                    push(0, 0x41, 4),
                    Op::Eq {
                        dest: 4,
                        left: V::Local(4),
                        right: V::Local(2),
                    },
                ],
                branch(4, 4, 9),
            ),
            block(vec![Op::IntoText { owner: 0 }], branch(3, 5, 6)),
            block(
                vec![
                    Op::At {
                        owner: 1,
                        index: V::U64(0),
                        dest: 5,
                    },
                    Op::Eq {
                        dest: 4,
                        left: V::Local(5),
                        right: V::U8(0x55),
                    },
                ],
                branch(4, 8, 7),
            ),
            block(
                vec![
                    Op::Len { owner: 1, dest: 6 },
                    Op::Eq {
                        dest: 4,
                        left: V::Local(6),
                        right: V::U64(0),
                    },
                ],
                branch(4, 8, 7),
            ),
            block(vec![Op::Drop { owner: 1 }, Op::Drop { owner: 0 }], ret(99)),
            block(vec![Op::Drop { owner: 1 }, Op::Drop { owner: 0 }], ret(0)),
            block(vec![Op::Drop { owner: 1 }, Op::Drop { owner: 0 }], ret(99)),
        ],
    };
    let proof = verify_byte_buffer_multi(&f, OK).unwrap();
    assert_eq!(proof.normal_paths(), 4);
    let reference = rable_semantics::byte_buffer_cfg::explore_closed_multi(&f, 65_536).unwrap();
    proof.check_reference_observations(&reference).unwrap();
    // Replacing roundtrip ASCII by invalid continuation makes the next
    // conversion fail exactly on successful reserve of owner 0.
    f.blocks[3].ops[1] = push(0, 0x80, 4);
    assert!(matches!(
        verify_byte_buffer_multi(&f, OK),
        Err(E::InvalidUtf8 {
            owner: 0,
            block: 4,
            ..
        })
    ));
}

#[test]
fn repeated_conversion_scans_keep_existing_byte_work_budget() {
    let mut f = convert(&[b'a'; 500]);
    f.blocks[0].ops[1] = reserve(0, 1024, 1);
    f.blocks[0].ops.truncate(502);
    for _ in 0..150 {
        f.blocks[0]
            .ops
            .extend([Op::IntoText { owner: 0 }, Op::IntoBytes { owner: 0 }]);
    }
    f.blocks[0].ops.push(Op::Drop { owner: 0 });
    assert!(matches!(verify_byte_buffer(&f, OK), Err(E::ResourceLimit)));
}

#[test]
fn incompatible_text_byte_join_is_structurally_rejected() {
    let f = BufferFunction {
        locals: vec![T::Owner],
        params: vec![],
        return_type: Some(T::U8),
        entry: 0,
        blocks: vec![
            block(
                vec![Op::Empty { owner: 0 }],
                Exit::Branch {
                    condition: V::Bool(true),
                    then_block: 1,
                    else_block: 2,
                },
            ),
            block(vec![Op::IntoText { owner: 0 }], Exit::Goto(3)),
            block(vec![], Exit::Goto(3)),
            block(vec![Op::Drop { owner: 0 }], ret(0)),
        ],
    };
    assert!(matches!(verify_byte_buffer(&f, OK), Err(E::Structural(_))));
}
#[test]
fn independent_partial_observation_of_empty_denial_does_not_hide_invalid_retag() {
    use rable_semantics::byte_buffer_cfg::{Fault, Stop, explore_closed_multi};
    let f = convert(&[0xed, 0xa0, 0x80]);
    assert!(matches!(
        verify_byte_buffer(&f, OK),
        Err(E::InvalidUtf8 { owner: 0, .. })
    ));
    let report = explore_closed_multi(&f, 65_536).unwrap();
    assert_eq!(report.normal_paths(), 1);
    assert_eq!(report.complete_normal_observations(), None);
    assert_eq!(report.stopped().len(), 1);
    assert_eq!(
        report.stopped()[0].reason,
        Stop::Fault(Fault::Memory(rable_semantics::byte_vec::Fault::InvalidUtf8))
    );
}
