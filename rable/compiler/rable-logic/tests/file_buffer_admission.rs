use rable_logic::{
    ByteBufferError as E, ProofFileOpenOutcome as Open, ProofFileReadOutcome as Read, ProofValue,
    verify_byte_buffer_file, verify_byte_buffer_multi,
};
use rable_mir::byte_buffer::{Block, BufferFunction, Exit, LocalType as T, Op, Operand as V};

fn block(ops: Vec<Op>, exit: Exit) -> Block {
    Block { ops, exit }
}
fn ret(ops: Vec<Op>, value: V) -> Block {
    block(ops, Exit::Return(Some(value)))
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
        success: 3,
    }
}
fn push(owner: usize, byte: u8) -> Op {
    Op::Push {
        owner,
        byte: V::U8(byte),
        success: 3,
    }
}
fn close() -> Op {
    Op::FileClose {
        file: 2,
        success: 3,
    }
}
fn drop(owner: usize) -> Op {
    Op::Drop { owner }
}
fn read(requested: V) -> Op {
    Op::FileReadInto {
        file: 2,
        owner: 1,
        requested,
        actual: 6,
        status: 5,
    }
}

fn reader() -> BufferFunction {
    BufferFunction {
        locals: vec![
            T::Owner,
            T::Owner,
            T::File,
            T::Bool,
            T::U8,
            T::U8,
            T::U64,
            T::U8,
            T::Bool,
            T::U64,
        ],
        params: vec![],
        return_type: Some(T::U8),
        entry: 0,
        blocks: vec![
            block(
                vec![Op::Empty { owner: 0 }, reserve(0, 1), push(0, b'a')],
                Exit::TryOpenReadonly {
                    path: 0,
                    file: 2,
                    error: 4,
                    ok_block: 1,
                    err_block: 8,
                },
            ),
            block(
                vec![drop(0), Op::Empty { owner: 1 }, reserve(1, 2)],
                branch(3, 2, 6),
            ),
            block(
                vec![
                    push(1, b'x'),
                    Op::Assign {
                        dest: 6,
                        value: V::U64(99),
                    },
                    read(V::U64(1)),
                    Op::Eq {
                        dest: 8,
                        left: V::Local(5),
                        right: V::U8(0),
                    },
                ],
                branch(8, 3, 4),
            ),
            block(
                vec![
                    Op::At {
                        owner: 1,
                        index: V::U64(1),
                        dest: 7,
                    },
                    close(),
                    drop(1),
                ],
                branch(3, 5, 7),
            ),
            block(
                vec![
                    Op::Assign {
                        dest: 7,
                        value: V::Local(5),
                    },
                    close(),
                    drop(1),
                ],
                branch(3, 5, 7),
            ),
            ret(vec![], V::Local(7)),
            block(vec![close(), drop(1)], branch(3, 9, 7)),
            ret(vec![], V::U8(7)),
            ret(vec![drop(0)], V::Local(4)),
            ret(vec![], V::U8(5)),
        ],
    }
}
fn all() -> Vec<Option<V>> {
    (0..=u8::MAX).map(|n| Some(V::U8(n))).collect()
}

#[test]
fn fresh_file_one_byte_reads_preserve_exact_prefix_and_all_close_statuses() {
    let f = reader();
    let proof = verify_byte_buffer_file(&f, &all()).unwrap();
    assert_eq!(proof.function(), &f);
    assert_eq!(proof.normal_paths(), 520);
    assert!(verify_byte_buffer_multi(&f, &all()).is_err());
    let obs = proof.observed_normal_observations();
    assert!(obs.iter().any(|o| {
        o.open
            .as_ref()
            .is_some_and(|x| x.path.is_empty() && x.outcome == Open::Error(3))
            && o.read.is_none()
            && o.close.is_none()
            && o.return_value == ProofValue::U8(3)
    }));
    assert!(obs.iter().any(|o| {
        o.open
            .as_ref()
            .is_some_and(|x| x.path == b"a" && x.outcome == Open::Error(1))
            && o.read.is_none()
            && o.close.is_none()
            && o.return_value == ProofValue::U8(1)
    }));
    assert!(
        obs.iter()
            .all(|o| !o.open.as_ref().is_some_and(|x| x.outcome == Open::Error(4)))
    );
    for byte in 0..=u8::MAX {
        let cases: Vec<_> = obs
            .iter()
            .filter(|o| {
                o.read
                    .as_ref()
                    .is_some_and(|r| r.outcome == Read::Data(byte))
            })
            .collect();
        assert_eq!(cases.len(), 2, "{byte}");
        for case in cases {
            let r = case.read.as_ref().unwrap();
            assert_eq!(r.destination, 1);
            assert_eq!(r.requested, 1);
            assert_eq!(r.prefix_after, vec![b'x', byte]);
            assert_eq!(case.open.as_ref().unwrap().outcome, Open::Opened);
            assert_eq!(
                case.return_value,
                ProofValue::U8(if case.close == Some(true) { byte } else { 7 })
            );
        }
    }
    for (outcome, code) in [(Read::Eof, 1), (Read::Error, 2)] {
        let cases: Vec<_> = obs
            .iter()
            .filter(|o| o.read.as_ref().is_some_and(|r| r.outcome == outcome))
            .collect();
        assert_eq!(cases.len(), 2);
        for case in cases {
            assert_eq!(case.read.as_ref().unwrap().prefix_after, b"x");
            assert_eq!(
                case.return_value,
                ProofValue::U8(if case.close == Some(true) { code } else { 7 })
            );
        }
    }
    let mut allowed = all();
    allowed.retain(|v| *v != Some(V::U8(254)));
    assert!(matches!(
        verify_byte_buffer_file(&f, &allowed),
        Err(E::UnexpectedReturn {
            actual: Some(V::U8(254)),
            ..
        })
    ));
}

#[test]
fn read_count_and_spare_preconditions_are_separate_from_host_errors() {
    let mut f = reader();
    f.blocks[2].ops[2] = read(V::U64(2));
    assert!(matches!(
        verify_byte_buffer_file(&f, &all()),
        Err(E::FileReadRange {
            requested: 2,
            spare: 1,
            ..
        })
    ));
    f.blocks[1].ops[2] = reserve(1, 3);
    assert!(matches!(
        verify_byte_buffer_file(&f, &all()),
        Err(E::UnsupportedFileReadCount { requested: 2, .. })
    ));
    f.blocks[2].ops[2] = Op::Assign {
        dest: 9,
        value: V::U64(0),
    };
    f.blocks[2].ops.insert(3, read(V::Local(9)));
    assert!(matches!(
        verify_byte_buffer_file(&f, &all()),
        Err(E::FileReadRange { requested: 0, .. })
    ));
    f.blocks[2].ops[2] = Op::Assign {
        dest: 9,
        value: V::U64(1),
    };
    assert!(verify_byte_buffer_file(&f, &all()).is_ok());
}

#[test]
fn exact_path_predicate_is_stricter_than_raw_open() {
    let mut f = reader();
    // Closing without a read stays legal. The raw path need not be UTF-8.
    f.blocks[1] = block(vec![close(), drop(0)], branch(3, 5, 7));
    f.blocks[5] = ret(vec![], V::U8(0));
    // Keep an unreachable but typed read site; its targets remain valid.
    f.blocks[0].ops[2] = push(0, 0xff);
    f.blocks[0].ops.push(Op::PathValid { path: 0, dest: 8 });
    let proof = verify_byte_buffer_file(&f, &all()).unwrap();
    let obs = proof.observed_normal_observations();
    assert!(obs.iter().any(|o| {
        o.open
            .as_ref()
            .is_some_and(|x| x.path == [0xff] && x.outcome == Open::Opened)
    }));
    assert!(obs.iter().any(|o| {
        o.open
            .as_ref()
            .is_some_and(|x| x.path == [0xff] && x.outcome == Open::Error(1))
    }));
    // Application predicate gates opening; malformed raw input now takes
    // invalid path branch, with no modeled host interaction.
    let open = f.blocks[0].exit.clone();
    let next = f.blocks.len();
    f.blocks[0].exit = branch(8, next, next + 1);
    f.blocks.push(block(vec![], open));
    f.blocks.push(ret(vec![drop(0)], V::U8(6)));
    let proof = verify_byte_buffer_file(&f, &[Some(V::U8(6))]).unwrap();
    assert_eq!(proof.normal_paths(), 2);
    assert!(
        proof
            .observed_normal_observations()
            .iter()
            .all(|o| o.open.is_none() && o.read.is_none() && o.close.is_none())
    );
}

#[test]
fn impossible_structural_branches_and_stale_file_use_are_rejected() {
    let mut f = reader();
    f.blocks[8].ops.insert(0, close());
    assert!(matches!(
        verify_byte_buffer_file(&f, &all()),
        Err(E::Structural(_))
    ));
    f.blocks[8].ops.remove(0);
    f.blocks[3].ops.insert(2, close());
    assert!(matches!(
        verify_byte_buffer_file(&f, &all()),
        Err(E::Structural(_))
    ));
    f.blocks[3].ops.remove(2);
    f.blocks[4].ops.remove(1);
    assert!(matches!(
        verify_byte_buffer_file(&f, &all()),
        Err(E::Structural(_))
    ));
    f.blocks[4].ops.insert(1, close());
    f.blocks[8].exit = Exit::Goto(0);
    assert!(verify_byte_buffer_file(&f, &all()).is_err());
}

#[test]
fn source_fixture_has_all_ordinary_effect_outcomes() {
    let source = include_str!("../../rable-mir/tests/fixtures/byte-buffer/file-read.rb");
    let (f, allowed) =
        rable_mir::byte_buffer::lower_source_file(&rable_syntax::parse(source).unwrap()).unwrap();
    let proof = verify_byte_buffer_file(&f, &allowed).unwrap();
    assert_eq!(proof.normal_paths(), 520);
    assert!(
        proof
            .observed_normal_observations()
            .iter()
            .any(|o| o.open.is_none() && o.return_value == ProofValue::U8(5))
    );
    assert!(
        proof
            .observed_normal_observations()
            .iter()
            .any(|o| o.close == Some(false) && o.return_value == ProofValue::U8(7))
    );
}

#[test]
fn large_prefix_snapshot_budget_is_inconclusive() {
    let mut f = reader();
    f.blocks[1].ops[2] = reserve(1, 258);
    let additional = std::iter::repeat_n(push(1, b'x'), 256);
    f.blocks[2].ops.splice(0..0, additional);
    assert_eq!(
        verify_byte_buffer_file(&f, &all()).unwrap_err(),
        E::ResourceLimit
    );
}

#[test]
fn exact_model_comparison_requires_prefix_and_close_correlation() {
    use rable_logic::FileObservationMismatch as M;
    use rable_semantics::byte_buffer_cfg::explore_closed_file;
    let f = reader();
    let proof = verify_byte_buffer_file(&f, &all()).unwrap();
    let reference = explore_closed_file(&f, 65_536).unwrap();
    assert_eq!(reference.normal_paths(), 520);
    proof.check_reference_observations(&reference).unwrap();

    let mut wrong = f.clone();
    wrong.blocks[2].ops[0] = push(1, b'y');
    let wrong = explore_closed_file(&wrong, 65_536).unwrap();
    assert_eq!(wrong.normal_paths(), reference.normal_paths());
    assert_eq!(
        wrong.observed_returns().len(),
        reference.observed_returns().len()
    );
    assert!(
        wrong
            .observed_returns()
            .iter()
            .all(|v| reference.observed_returns().contains(v))
    );
    assert!(matches!(
        proof.check_reference_observations(&wrong),
        Err(M::Missing(_))
    ));

    let mut wrong = f.clone();
    wrong.blocks[3].exit = branch(3, 7, 5);
    let wrong = explore_closed_file(&wrong, 65_536).unwrap();
    assert_eq!(wrong.normal_paths(), reference.normal_paths());
    assert_eq!(
        wrong.observed_returns().len(),
        reference.observed_returns().len()
    );
    assert!(
        wrong
            .observed_returns()
            .iter()
            .all(|v| reference.observed_returns().contains(v))
    );
    assert!(matches!(
        proof.check_reference_observations(&wrong),
        Err(M::Missing(_))
    ));

    let partial = explore_closed_file(&f, 8).unwrap();
    assert_eq!(
        proof.check_reference_observations(&partial),
        Err(M::Incomplete)
    );
}

#[test]
fn source_and_reference_agree_on_all_ordinary_effect_outcomes() {
    let source = include_str!("../../rable-mir/tests/fixtures/byte-buffer/file-read.rb");
    let (f, allowed) =
        rable_mir::byte_buffer::lower_source_file(&rable_syntax::parse(source).unwrap()).unwrap();
    let proof = verify_byte_buffer_file(&f, &allowed).unwrap();
    let reference = rable_semantics::byte_buffer_cfg::explore_closed_file(&f, 65_536).unwrap();
    assert_eq!(reference.normal_paths(), 520);
    proof.check_reference_observations(&reference).unwrap();
}
