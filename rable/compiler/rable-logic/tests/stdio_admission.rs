use rable_logic::{
    ByteBufferError as E, ObservationMismatch, ProofNormalObservation, ProofReadOutcome,
    ProofValue, ProofWriteObservation, verify_byte_buffer,
};
use rable_mir::byte_buffer::{Block, BufferFunction, Exit, LocalType as T, Op, Operand as V};

fn independent_reference(f: &BufferFunction, allowed: &[Option<V>], normal_paths: usize) {
    use rable_semantics::byte_buffer_cfg::explore_closed;
    let proof = verify_byte_buffer(f, allowed).unwrap();
    let reference = explore_closed(f, 65_536).unwrap();
    assert_eq!(reference.normal_paths(), normal_paths);
    assert_eq!(proof.normal_paths(), normal_paths);
    proof.check_reference_observations(&reference).unwrap();
}

fn ret(n: u8) -> Exit {
    Exit::Return(Some(V::U8(n)))
}
fn read() -> BufferFunction {
    BufferFunction {
        locals: vec![T::U8, T::U8, T::Bool, T::Bool, T::Owner],
        params: vec![],
        return_type: Some(T::U8),
        entry: 0,
        blocks: vec![Block {
            ops: vec![
                Op::Assign {
                    dest: 0,
                    value: V::U8(99),
                },
                Op::ReadStdinByte { byte: 0, status: 1 },
            ],
            exit: Exit::Return(Some(V::Local(0))),
        }],
    }
}

#[test]
fn all_256_read_values_are_explored_including_rare_byte() {
    let f = read();
    let mut allowed: Vec<_> = (0..=u8::MAX).map(|n| Some(V::U8(n))).collect();
    let proof = verify_byte_buffer(&f, &allowed).unwrap();
    assert_eq!(proof.observed_returns().len(), 256);
    independent_reference(&f, &allowed, 258);
    for ret in &allowed {
        assert!(proof.observed_returns().contains(ret));
    }
    allowed.retain(|v| *v != Some(V::U8(193)));
    assert!(matches!(
        verify_byte_buffer(&f, &allowed),
        Err(E::UnexpectedReturn {
            actual: Some(V::U8(193)),
            ..
        })
    ));
}

#[test]
fn eof_and_error_each_remain_distinct_normal_results() {
    let mut f = read();
    f.blocks[0].exit = Exit::Return(Some(V::Local(1)));
    let all = [Some(V::U8(0)), Some(V::U8(1)), Some(V::U8(2))];
    let proof = verify_byte_buffer(&f, &all).unwrap();
    assert_eq!(proof.observed_returns().len(), 3);
    for missing in 1..=2 {
        let allowed: Vec<_> = all
            .iter()
            .copied()
            .filter(|v| *v != Some(V::U8(missing)))
            .collect();
        assert!(matches!(verify_byte_buffer(&f,&allowed),
            Err(E::UnexpectedReturn{actual:Some(V::U8(n)),..}) if n==missing));
    }
}

#[test]
fn failed_read_clears_previous_byte_and_equality_is_typed() {
    let mut f = read();
    f.blocks[0].ops.push(Op::Eq {
        dest: 2,
        left: V::Local(1),
        right: V::U8(0),
    });
    f.blocks[0].exit = Exit::Branch {
        condition: V::Local(2),
        then_block: 1,
        else_block: 2,
    };
    f.blocks.extend([
        Block {
            ops: vec![],
            exit: ret(0),
        },
        Block {
            ops: vec![],
            exit: Exit::Return(Some(V::Local(0))),
        },
    ]);
    assert!(verify_byte_buffer(&f, &[Some(V::U8(0))]).is_ok());
    f.blocks[0].ops[2] = Op::Eq {
        dest: 2,
        left: V::Local(1),
        right: V::U64(0),
    };
    assert!(matches!(
        verify_byte_buffer(&f, &[Some(V::U8(0))]),
        Err(E::Structural(_))
    ));
}

#[test]
fn write_denial_never_passes_success_only_contract() {
    let mut f = read();
    f.blocks[0].ops.push(Op::WriteStdoutByte {
        byte: V::Local(0),
        success: 2,
    });
    f.return_type = Some(T::Bool);
    f.blocks[0].exit = Exit::Return(Some(V::Local(2)));
    let all = [Some(V::Bool(true)), Some(V::Bool(false))];
    independent_reference(&f, &all, 258 * 2);
    assert_eq!(
        verify_byte_buffer(&f, &all)
            .unwrap()
            .observed_returns()
            .len(),
        2
    );
    assert!(matches!(
        verify_byte_buffer(&f, &all[..1]),
        Err(E::UnexpectedReturn {
            actual: Some(V::Bool(false)),
            ..
        })
    ));
}

#[test]
fn io_branches_preserve_allocator_failure_and_buffer_contents() {
    let mut f = read();
    f.blocks[0].ops.extend([
        Op::Empty { owner: 4 },
        Op::ReserveTo {
            owner: 4,
            capacity: V::U64(1),
            success: 2,
        },
    ]);
    f.blocks[0].exit = Exit::Branch {
        condition: V::Local(2),
        then_block: 1,
        else_block: 2,
    };
    f.blocks.extend([
        Block {
            ops: vec![
                Op::Push {
                    owner: 4,
                    byte: V::Local(0),
                    success: 2,
                },
                Op::At {
                    owner: 4,
                    index: V::U64(0),
                    dest: 1,
                },
                Op::WriteStdoutByte {
                    byte: V::Local(1),
                    success: 3,
                },
                Op::Drop { owner: 4 },
            ],
            exit: Exit::Branch {
                condition: V::Local(3),
                then_block: 3,
                else_block: 4,
            },
        },
        Block {
            ops: vec![Op::Drop { owner: 4 }],
            exit: ret(2),
        },
        Block {
            ops: vec![],
            exit: ret(0),
        },
        Block {
            ops: vec![],
            exit: ret(1),
        },
    ]);
    let allowed = [Some(V::U8(0)), Some(V::U8(1)), Some(V::U8(2))];
    independent_reference(&f, &allowed, 258 * 3);
    assert_eq!(
        verify_byte_buffer(&f, &allowed)
            .unwrap()
            .observed_returns()
            .len(),
        3
    );
    assert!(matches!(
        verify_byte_buffer(&f, &allowed[..2]),
        Err(E::UnexpectedReturn {
            actual: Some(V::U8(2)),
            ..
        })
    ));
    f.blocks[0].exit = Exit::Goto(1);
    assert!(matches!(
        verify_byte_buffer(&f, &allowed),
        Err(E::OutOfBounds { initialized: 0, .. })
    ));
}

#[test]
fn read_requires_distinct_initialized_writable_byte_place() {
    let mut f = read();
    f.blocks[0].ops.remove(0);
    let allowed = [Some(V::U8(0))];
    assert!(matches!(
        verify_byte_buffer(&f, &allowed),
        Err(E::Structural(_))
    ));
    f = read();
    f.blocks[0].ops[1] = Op::ReadStdinByte { byte: 0, status: 0 };
    assert!(matches!(
        verify_byte_buffer(&f, &allowed),
        Err(E::Structural(_))
    ));
}

#[test]
fn effect_caps_and_state_budget_fail_closed() {
    let mut f = read();
    f.blocks[0].exit = ret(0);
    f.blocks[0]
        .ops
        .push(Op::ReadStdinByte { byte: 0, status: 1 });
    let allowed = [Some(V::U8(0))];
    assert!(matches!(
        verify_byte_buffer(&f, &allowed),
        Err(E::ResourceLimit)
    ));
    f = read();
    f.blocks[0].exit = ret(0);
    f.blocks[0].ops.extend([
        Op::WriteStdoutByte {
            byte: V::Local(0),
            success: 2,
        },
        Op::WriteStdoutByte {
            byte: V::Local(0),
            success: 2,
        },
    ]);
    assert!(matches!(
        verify_byte_buffer(&f, &allowed),
        Err(E::ResourceLimit)
    ));
    f = read();
    f.blocks[0].exit = ret(0);
    f.blocks[0].ops.push(Op::Empty { owner: 4 });
    for cap in 1..=8 {
        f.blocks[0].ops.push(Op::ReserveTo {
            owner: 4,
            capacity: V::U64(cap),
            success: 2,
        });
    }
    f.blocks[0].ops.push(Op::Drop { owner: 4 });
    assert!(matches!(
        verify_byte_buffer(&f, &allowed),
        Err(E::ResourceLimit)
    ));
}

fn echo() -> BufferFunction {
    let mut f = read();
    f.blocks[0].ops.push(Op::Eq {
        dest: 2,
        left: V::Local(1),
        right: V::U8(0),
    });
    f.blocks[0].exit = Exit::Branch {
        condition: V::Local(2),
        then_block: 1,
        else_block: 2,
    };
    f.blocks.extend([
        Block {
            ops: vec![Op::WriteStdoutByte {
                byte: V::Local(0),
                success: 3,
            }],
            exit: Exit::Branch {
                condition: V::Local(3),
                then_block: 3,
                else_block: 4,
            },
        },
        Block {
            ops: vec![],
            exit: Exit::Return(Some(V::Local(1))),
        },
        Block {
            ops: vec![],
            exit: ret(0),
        },
        Block {
            ops: vec![],
            exit: ret(2),
        },
    ]);
    f
}
const ECHO_ALLOWED: &[Option<V>] = &[Some(V::U8(0)), Some(V::U8(1)), Some(V::U8(2))];

#[test]
fn echo_relation_has_exact_input_output_and_return_correlation() {
    use ProofReadOutcome as In;
    let f = echo();
    independent_reference(&f, ECHO_ALLOWED, 514);
    let proof = verify_byte_buffer(&f, ECHO_ALLOWED).unwrap();
    let relation = proof.observed_normal_observations();
    assert_eq!(relation.len(), 514);
    for byte in 0..=u8::MAX {
        for success in [true, false] {
            let obs = ProofNormalObservation {
                read: Some(In::Byte(byte)),
                write: Some(ProofWriteObservation { byte, success }),
                return_value: ProofValue::U8(if success { 0 } else { 2 }),
            };
            assert!(relation.contains(&obs));
            assert_eq!(obs.stdout_byte(), success.then_some(byte));
        }
    }
    for (event, status) in [(In::Eof, 1), (In::Error, 2)] {
        assert!(relation.contains(&ProofNormalObservation {
            read: Some(event),
            write: None,
            return_value: ProofValue::U8(status)
        }));
    }
}

#[test]
fn same_marginal_sets_and_path_count_do_not_hide_wrong_correlation() {
    use rable_semantics::byte_buffer_cfg::explore_closed;
    let f = echo();
    let proof = verify_byte_buffer(&f, ECHO_ALLOWED).unwrap();
    let correct = explore_closed(&f, 65_536).unwrap();
    proof.check_reference_observations(&correct).unwrap();
    let mut wrong = f.clone();
    // Exactly the same possible inputs, attempted bytes, status flags,
    // scalar return set and number of paths, but return the opposite
    // scalar result when the write succeeds.
    wrong.blocks[3].exit = ret(2);
    wrong.blocks[4].exit = ret(0);
    let incorrect = explore_closed(&wrong, 65_536).unwrap();
    assert_eq!(correct.normal_paths(), incorrect.normal_paths());
    assert!(
        correct
            .complete_normal_returns()
            .unwrap()
            .iter()
            .all(|r| incorrect.complete_normal_returns().unwrap().contains(r))
    );
    assert!(matches!(
        proof.check_reference_observations(&incorrect),
        Err(ObservationMismatch::Missing(_))
    ));
    // Matching some outcomes or just the return set after fuel exhaustion
    // cannot satisfy the comparator.
    let partial = explore_closed(&f, 10).unwrap();
    assert_eq!(
        proof.check_reference_observations(&partial),
        Err(ObservationMismatch::Incomplete)
    );
}

#[test]
fn unattempted_and_failed_write_are_not_interchangeable() {
    use ProofReadOutcome as In;
    let proof = verify_byte_buffer(&echo(), ECHO_ALLOWED).unwrap();
    let relation = proof.observed_normal_observations();
    let eof = ProofNormalObservation {
        read: Some(In::Eof),
        write: None,
        return_value: ProofValue::U8(1),
    };
    assert!(relation.contains(&eof));
    assert!(!relation.contains(&ProofNormalObservation {
        write: Some(ProofWriteObservation {
            byte: 0,
            success: false
        }),
        ..eof
    }));
    // Failed writes carry the actual attempted byte, including nonzero.
    assert!(relation.contains(&ProofNormalObservation {
        read: Some(In::Byte(193)),
        write: Some(ProofWriteObservation {
            byte: 193,
            success: false
        }),
        return_value: ProofValue::U8(2)
    }));
    assert!(!relation.contains(&ProofNormalObservation {
        read: Some(In::Byte(193)),
        write: Some(ProofWriteObservation {
            byte: 0,
            success: false
        }),
        return_value: ProofValue::U8(2)
    }));
}

#[test]
fn swapping_two_input_bytes_is_detected_even_with_identical_output_sets() {
    use rable_semantics::byte_buffer_cfg::explore_closed;
    let f = echo();
    let proof = verify_byte_buffer(&f, ECHO_ALLOWED).unwrap();
    let mut swapped = f.clone();
    // Two input bytes are exchanged before the single write; every
    // individual byte still appears in the set of possible writes with
    // exactly the same return statuses. The input/write relation differs.
    let write = swapped.blocks[1].clone();
    swapped.blocks[1] = Block {
        ops: vec![Op::Eq {
            dest: 2,
            left: V::Local(0),
            right: V::U8(17),
        }],
        exit: Exit::Branch {
            condition: V::Local(2),
            then_block: 5,
            else_block: 6,
        },
    };
    swapped.blocks.extend([
        Block {
            ops: vec![Op::Assign {
                dest: 0,
                value: V::U8(42),
            }],
            exit: Exit::Goto(8),
        },
        Block {
            ops: vec![Op::Eq {
                dest: 2,
                left: V::Local(0),
                right: V::U8(42),
            }],
            exit: Exit::Branch {
                condition: V::Local(2),
                then_block: 7,
                else_block: 8,
            },
        },
        Block {
            ops: vec![Op::Assign {
                dest: 0,
                value: V::U8(17),
            }],
            exit: Exit::Goto(8),
        },
        write,
    ]);
    let reference = explore_closed(&swapped, 65_536).unwrap();
    assert_eq!(reference.normal_paths(), 514);
    let observations = reference.complete_normal_observations().unwrap();
    assert_eq!(observations.len(), 514);
    for value in 0..=u8::MAX {
        assert!(observations.iter().any(|o| o.stdout_byte() == Some(value)));
    }
    assert!(matches!(
        proof.check_reference_observations(&reference),
        Err(ObservationMismatch::Missing(_))
    ));
}
