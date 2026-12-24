use rable_logic::{
    ByteBufferError as E, ProofReadOutcome, ProofValue, verify_byte_buffer,
    verify_byte_buffer_multi,
};
use rable_mir::byte_buffer::{Block, BufferFunction, Exit, LocalType as T, Op, Operand as V};

fn block(ops: Vec<Op>, exit: Exit) -> Block {
    Block { ops, exit }
}
fn ret(ops: Vec<Op>, value: V) -> Block {
    block(ops, Exit::Return(Some(value)))
}
fn convert(ok_block: usize, err_block: usize) -> Exit {
    Exit::TryIntoText {
        owner: 0,
        ok_block,
        err_block,
    }
}
fn branch(condition: usize, then_block: usize, else_block: usize) -> Exit {
    Exit::Branch {
        condition: V::Local(condition),
        then_block,
        else_block,
    }
}
fn reserve(owner: usize, capacity: u64) -> Op {
    Op::ReserveTo {
        owner,
        capacity: V::U64(capacity),
        success: 1,
    }
}
fn push(owner: usize, byte: V) -> Op {
    Op::Push {
        owner,
        byte,
        success: 1,
    }
}
fn drop(owner: usize) -> Op {
    Op::Drop { owner }
}
fn function(blocks: Vec<Block>) -> BufferFunction {
    BufferFunction {
        locals: vec![T::Owner, T::Bool, T::U8, T::U8, T::Bool, T::U64],
        params: vec![],
        return_type: Some(T::U8),
        entry: 0,
        blocks,
    }
}
fn cross_check(f: &BufferFunction, allowed: &[Option<V>], normal_paths: usize) {
    let proof = verify_byte_buffer_multi(f, allowed).unwrap();
    let reference = rable_semantics::byte_buffer_cfg::explore_closed_multi(f, 65_536).unwrap();
    assert_eq!(proof.function(), f);
    assert_eq!(proof.normal_paths(), normal_paths);
    proof.check_reference_observations(&reference).unwrap();
}

#[test]
fn current_input_and_allocation_outcome_select_exactly_one_edge() {
    let f = function(vec![
        block(
            vec![
                Op::Empty { owner: 0 },
                reserve(0, 2),
                Op::Assign {
                    dest: 2,
                    value: V::U8(77),
                },
                Op::ReadStdinByte { byte: 2, status: 3 },
                push(0, V::Local(2)),
            ],
            convert(1, 2),
        ),
        ret(
            vec![Op::IntoBytes { owner: 0 }, push(0, V::U8(b'x')), drop(0)],
            V::U8(1),
        ),
        ret(
            vec![
                Op::At {
                    owner: 0,
                    index: V::U64(0),
                    dest: 2,
                },
                drop(0),
            ],
            V::Local(2),
        ),
    ]);
    let mut allowed: Vec<_> = (128..=255).map(|n| Some(V::U8(n))).collect();
    allowed.push(Some(V::U8(1)));
    cross_check(&f, &allowed, 516);
    let proof = verify_byte_buffer(&f, &allowed).unwrap();
    for b in 0..=u8::MAX {
        let actual: Vec<_> = proof
            .observed_normal_observations()
            .iter()
            .filter(|o| o.read == Some(ProofReadOutcome::Byte(b)))
            .map(|o| o.return_value)
            .collect();
        if b < 128 {
            assert_eq!(actual, vec![ProofValue::U8(1)]);
        } else {
            assert_eq!(actual, vec![ProofValue::U8(1), ProofValue::U8(b)]);
        }
    }
    for outcome in [ProofReadOutcome::Eof, ProofReadOutcome::Error] {
        assert_eq!(
            proof
                .observed_normal_observations()
                .iter()
                .filter(|o| o.read == Some(outcome))
                .map(|o| o.return_value)
                .collect::<Vec<_>>(),
            vec![ProofValue::U8(1)]
        );
    }
    allowed.retain(|v| *v != Some(V::U8(254)));
    assert!(matches!(
        verify_byte_buffer(&f, &allowed),
        Err(E::UnexpectedReturn {
            block: 2,
            actual: Some(V::U8(254)),
        })
    ));
}

#[test]
fn stale_utf8_boolean_is_not_a_proof_for_the_current_prefix() {
    let allowed = [Some(V::U8(1)), Some(V::U8(2))];
    let mut f = function(vec![
        block(
            vec![
                Op::Empty { owner: 0 },
                reserve(0, 2),
                Op::Utf8Valid { owner: 0, dest: 4 },
                push(0, V::U8(0xc2)),
            ],
            convert(1, 2),
        ),
        ret(vec![drop(0)], V::U8(1)),
        ret(vec![drop(0)], V::U8(2)),
    ]);
    cross_check(&f, &allowed, 2);
    assert!(matches!(
        verify_byte_buffer(&f, &allowed[..1]),
        Err(E::UnexpectedReturn {
            block: 2,
            actual: Some(V::U8(2)),
        })
    ));
    // A previous invalid query is equally irrelevant after completing the sequence.
    f.blocks[0]
        .ops
        .insert(4, Op::Utf8Valid { owner: 0, dest: 4 });
    f.blocks[0].ops.push(push(0, V::U8(0xa2)));
    cross_check(&f, &allowed[..1], 2);
}

#[test]
fn exact_utf8_boundaries_and_empty_denial() {
    for seq in [
        &[][..],
        &[0],
        &[0x7f],
        &[0xc2, 0x80],
        &[0xe0, 0xa0, 0x80],
        &[0xed, 0x9f, 0xbf],
        &[0xf4, 0x8f, 0xbf, 0xbf],
        &[0x80],
        &[0xc0, 0x80],
        &[0xed, 0xa0, 0x80],
        &[0xe2, 0x82],
        &[0xf4, 0x90, 0x80, 0x80],
    ] {
        let mut ops = vec![Op::Empty { owner: 0 }, reserve(0, 8)];
        ops.extend(seq.iter().map(|b| push(0, V::U8(*b))));
        let f = function(vec![
            block(ops, convert(1, 2)),
            ret(vec![drop(0)], V::U8(1)),
            ret(vec![drop(0)], V::U8(2)),
        ]);
        let expected = [Some(V::U8(1)), Some(V::U8(2))];
        let allowed = if std::str::from_utf8(seq).is_ok() {
            &expected[..1]
        } else {
            &expected[..]
        };
        cross_check(&f, allowed, 2);
        assert_eq!(
            verify_byte_buffer(&f, allowed)
                .unwrap()
                .observed_returns()
                .len(),
            allowed.len()
        );
    }
}

#[test]
fn retag_roundtrip_preserves_peer_owner_initialized_data_and_capacity() {
    let mut f = function(vec![
        block(
            vec![
                Op::Empty { owner: 0 },
                Op::Empty { owner: 6 },
                reserve(0, 2),
                reserve(6, 1),
                Op::Assign {
                    dest: 4,
                    value: V::Local(1),
                },
                push(0, V::U8(b'a')),
                push(6, V::U8(b'b')),
            ],
            convert(1, 7),
        ),
        block(
            vec![Op::IntoBytes { owner: 0 }, push(0, V::U8(b'x'))],
            branch(1, 2, 3),
        ),
        block(
            vec![
                Op::At {
                    owner: 0,
                    index: V::U64(1),
                    dest: 2,
                },
                Op::Eq {
                    dest: 1,
                    left: V::Local(2),
                    right: V::U8(b'x'),
                },
            ],
            branch(1, 3, 7),
        ),
        block(vec![], branch(4, 4, 5)),
        block(
            vec![
                Op::At {
                    owner: 6,
                    index: V::U64(0),
                    dest: 2,
                },
                Op::Eq {
                    dest: 1,
                    left: V::Local(2),
                    right: V::U8(b'b'),
                },
            ],
            branch(1, 6, 7),
        ),
        block(
            vec![
                Op::Len { owner: 6, dest: 5 },
                Op::Eq {
                    dest: 1,
                    left: V::Local(5),
                    right: V::U64(0),
                },
            ],
            branch(1, 6, 7),
        ),
        ret(vec![drop(0), drop(6)], V::U8(0)),
        ret(vec![drop(0), drop(6)], V::U8(99)),
    ]);
    f.locals.push(T::Owner);
    // The impossible Err edge is Bytes, as is the successful converted-back
    // slot. All later branch failures can join there without a kind mismatch.
    cross_check(&f, &[Some(V::U8(0))], 4);
}

#[test]
fn impossible_err_edge_is_still_checked_structurally() {
    let mut f = function(vec![
        block(vec![Op::Empty { owner: 0 }], convert(1, 2)),
        ret(vec![drop(0)], V::U8(1)),
        ret(vec![], V::U8(2)),
    ]);
    let allowed = [Some(V::U8(1))];
    assert!(matches!(
        verify_byte_buffer(&f, &allowed),
        Err(E::Structural(_))
    ));
    f.blocks[2].ops.push(drop(0));
    cross_check(&f, &allowed, 1);
    f.blocks[0].exit = convert(1, 1);
    assert!(matches!(
        verify_byte_buffer(&f, &allowed),
        Err(E::Structural(_))
    ));
    f.blocks[0].exit = convert(1, 200);
    assert!(matches!(
        verify_byte_buffer(&f, &allowed),
        Err(E::Structural(_))
    ));
}

#[test]
fn infeasible_backedge_is_not_an_acyclic_proof() {
    let f = function(vec![
        block(vec![Op::Empty { owner: 0 }], Exit::Goto(1)),
        block(vec![], convert(2, 1)),
        ret(vec![drop(0)], V::U8(1)),
    ]);
    assert!(verify_byte_buffer(&f, &[Some(V::U8(1))]).is_err());
}

#[test]
fn repeated_terminator_scans_count_against_the_proof_budget() {
    let mut ops = vec![Op::Empty { owner: 0 }, reserve(0, 1024)];
    ops.extend(std::iter::repeat_n(push(0, V::U8(b'a')), 1024));
    let err = 70;
    let mut blocks = vec![block(ops, convert(1, err))];
    for id in 1..err - 1 {
        blocks.push(block(
            vec![Op::IntoBytes { owner: 0 }],
            convert(id + 1, err),
        ));
    }
    blocks.push(ret(vec![drop(0)], V::U8(0)));
    blocks.push(ret(vec![drop(0)], V::U8(0)));
    let f = function(blocks);
    assert_eq!(
        verify_byte_buffer(&f, &[Some(V::U8(0))]).unwrap_err(),
        E::ResourceLimit
    );
}
