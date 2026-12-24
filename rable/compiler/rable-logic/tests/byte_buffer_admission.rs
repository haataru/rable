use rable_logic::{ByteBufferError as E, verify_byte_buffer};
use rable_mir::byte_buffer::{Block, BufferFunction, Exit, LocalType as T, Op, Operand as V};

fn ret(n: u8) -> Exit {
    Exit::Return(Some(V::U8(n)))
}
fn basic() -> BufferFunction {
    BufferFunction {
        locals: vec![T::Owner, T::Bool, T::U8],
        params: vec![],
        return_type: Some(T::U8),
        entry: 0,
        blocks: vec![
            Block {
                ops: vec![
                    Op::Empty { owner: 0 },
                    Op::ReserveTo {
                        owner: 0,
                        capacity: V::U64(1),
                        success: 1,
                    },
                ],
                exit: Exit::Branch {
                    condition: V::Local(1),
                    then_block: 1,
                    else_block: 2,
                },
            },
            Block {
                ops: vec![
                    Op::Push {
                        owner: 0,
                        byte: V::U8(42),
                        success: 1,
                    },
                    Op::At {
                        owner: 0,
                        index: V::U64(0),
                        dest: 2,
                    },
                    Op::Drop { owner: 0 },
                ],
                exit: Exit::Return(Some(V::Local(2))),
            },
            Block {
                ops: vec![Op::Drop { owner: 0 }],
                exit: ret(0),
            },
        ],
    }
}
const ALLOWED: &[Option<V>] = &[Some(V::U8(42)), Some(V::U8(0))];

#[test]
fn positive_and_denied_reservation_are_both_proved() {
    let mut f = basic();
    let token = verify_byte_buffer(&f, ALLOWED).unwrap();
    assert_eq!(token.function(), &f);
    assert_eq!(token.allowed_returns(), ALLOWED);
    assert_eq!(token.observed_returns(), ALLOWED);
    f.blocks[2].exit = ret(5);
    assert_ne!(token.function(), &f);
    assert!(matches!(
        verify_byte_buffer(&f, ALLOWED),
        Err(E::UnexpectedReturn {
            block: 2,
            actual: Some(V::U8(5))
        })
    ));
    assert!(matches!(
        verify_byte_buffer(token.function(), &ALLOWED[..1]),
        Err(E::UnexpectedReturn { block: 2, .. })
    ));
}

#[test]
fn ignored_failure_does_not_make_an_index_safe() {
    let mut f = basic();
    f.blocks[0].exit = Exit::Goto(1);
    // Structural owner is valid on both allocator outcomes, but denial
    // leaves capacity and length zero, so the subsequent read is illegal.
    assert!(matches!(
        verify_byte_buffer(&f, ALLOWED),
        Err(E::OutOfBounds {
            block: 1,
            op: 1,
            index: 0,
            initialized: 0
        })
    ));
}

#[test]
fn reserved_spare_and_wrong_return_cannot_pass() {
    let mut f = basic();
    f.blocks[1].ops[1] = Op::At {
        owner: 0,
        index: V::U64(1),
        dest: 2,
    };
    assert!(matches!(
        verify_byte_buffer(&f, ALLOWED),
        Err(E::OutOfBounds {
            block: 1,
            op: 1,
            index: 1,
            initialized: 1
        })
    ));
    f.blocks[1].ops[1] = Op::At {
        owner: 0,
        index: V::U64(u64::MAX),
        dest: 2,
    };
    assert!(matches!(
        verify_byte_buffer(&f, ALLOWED),
        Err(E::OutOfBounds {
            index: u64::MAX,
            ..
        })
    ));
    f = basic();
    f.blocks[1].ops[0] = Op::Push {
        owner: 0,
        byte: V::U8(43),
        success: 1,
    };
    assert!(matches!(
        verify_byte_buffer(&f, ALLOWED),
        Err(E::UnexpectedReturn {
            block: 1,
            actual: Some(V::U8(43))
        })
    ));
}

#[test]
fn structural_type_and_cleanup_guards_still_apply() {
    let mut f = basic();
    f.blocks[2].ops.clear();
    assert!(matches!(
        verify_byte_buffer(&f, ALLOWED),
        Err(E::Structural(_))
    ));
    f = basic();
    f.blocks[1].ops[1] = Op::At {
        owner: 0,
        index: V::U8(0),
        dest: 2,
    };
    assert!(matches!(
        verify_byte_buffer(&f, ALLOWED),
        Err(E::Structural(_))
    ));
    f.params.push(2);
    assert!(matches!(
        verify_byte_buffer(&f, ALLOWED),
        Err(E::UnsupportedParameters)
    ));
}

#[test]
fn typed_allowed_results_cannot_be_vacuous() {
    let f = basic();
    for invalid in [
        vec![],
        vec![None],
        vec![Some(V::U64(42))],
        vec![Some(V::Local(2))],
        vec![Some(V::Bool(true)), Some(V::U8(42))],
    ] {
        assert!(matches!(
            verify_byte_buffer(&f, &invalid),
            Err(E::InvalidAllowedReturns)
        ));
    }
    let unit = BufferFunction {
        locals: vec![],
        params: vec![],
        return_type: None,
        entry: 0,
        blocks: vec![Block {
            ops: vec![],
            exit: Exit::Return(None),
        }],
    };
    assert_eq!(
        verify_byte_buffer(&unit, &[None])
            .unwrap()
            .observed_returns(),
        &[None]
    );
}

#[test]
fn capacity_limits_noops_and_status_are_exact() {
    let mut f = basic();
    f.blocks[0].ops[1] = Op::ReserveTo {
        owner: 0,
        capacity: V::U64(u64::MAX),
        success: 1,
    };
    assert_eq!(
        verify_byte_buffer(&f, &ALLOWED[1..])
            .unwrap()
            .observed_returns(),
        &ALLOWED[1..]
    );
    f = basic();
    f.blocks[1].ops.insert(
        1,
        Op::ReserveTo {
            owner: 0,
            capacity: V::U64(0),
            success: 1,
        },
    );
    f.blocks[1].exit = Exit::Branch {
        condition: V::Local(1),
        then_block: 3,
        else_block: 4,
    };
    f.blocks.extend([
        Block {
            ops: vec![],
            exit: Exit::Return(Some(V::Local(2))),
        },
        Block {
            ops: vec![],
            exit: ret(99),
        },
    ]);
    // Lower reserve target succeeds deterministically; the structural
    // checker has validated both arms, but 99 is unreachable concretely.
    assert!(verify_byte_buffer(&f, ALLOWED).is_ok());
}

#[test]
fn drop_recreate_uses_fresh_empty_state() {
    let mut f = basic();
    f.blocks[1].ops.extend([
        Op::Empty { owner: 0 },
        Op::At {
            owner: 0,
            index: V::U64(0),
            dest: 2,
        },
        Op::Drop { owner: 0 },
    ]);
    assert!(matches!(
        verify_byte_buffer(&f, ALLOWED),
        Err(E::OutOfBounds { initialized: 0, .. })
    ));
}

#[test]
fn cycle_even_dead_not_supported_and_budget_never_admits() {
    let mut f = basic();
    f.blocks.push(Block {
        ops: vec![],
        exit: Exit::Goto(3),
    });
    assert!(matches!(verify_byte_buffer(&f, ALLOWED), Err(E::Cycle)));
    f = basic();
    // Increasing positive capacities spawn two possible states every time.
    f.blocks = vec![Block {
        ops: vec![Op::Empty { owner: 0 }],
        exit: ret(0),
    }];
    for cap in 1..=16 {
        f.blocks[0].ops.push(Op::ReserveTo {
            owner: 0,
            capacity: V::U64(cap),
            success: 1,
        });
    }
    f.blocks[0].ops.push(Op::Drop { owner: 0 });
    assert!(matches!(
        verify_byte_buffer(&f, &ALLOWED[1..]),
        Err(E::ResourceLimit)
    ));
    f.locals = vec![T::Bool; 257];
    assert!(matches!(
        verify_byte_buffer(&f, ALLOWED),
        Err(E::ResourceLimit)
    ));
}

#[test]
fn exact_length_and_contents_survive_failed_growth() {
    let mut f = basic();
    f.locals.push(T::U64);
    f.blocks[1].ops.insert(
        1,
        Op::ReserveTo {
            owner: 0,
            capacity: V::U64(8),
            success: 1,
        },
    );
    f.blocks[1].ops.insert(2, Op::Len { owner: 0, dest: 3 });
    f.blocks[1].ops[3] = Op::At {
        owner: 0,
        index: V::U64(0),
        dest: 2,
    };
    f.blocks[1].exit = Exit::Return(Some(V::Local(3)));
    f.blocks[2].exit = Exit::Return(Some(V::U64(0)));
    f.return_type = Some(T::U64);
    assert_eq!(
        verify_byte_buffer(&f, &[Some(V::U64(1)), Some(V::U64(0))])
            .unwrap()
            .observed_returns(),
        &[Some(V::U64(1)), Some(V::U64(0))]
    );
}
#[test]
fn full_push_is_false_and_does_not_replace_initialized_bytes() {
    let mut f = basic();
    // First successful reserve is exactly one byte. A second push cannot
    // replace that byte or grow the vector; it must return false.
    f.blocks[1].ops.insert(
        1,
        Op::Push {
            owner: 0,
            byte: V::U8(99),
            success: 1,
        },
    );
    f.blocks[1].exit = Exit::Branch {
        condition: V::Local(1),
        then_block: 3,
        else_block: 4,
    };
    f.blocks.extend([
        Block {
            ops: vec![],
            exit: ret(88),
        },
        Block {
            ops: vec![],
            exit: Exit::Return(Some(V::Local(2))),
        },
    ]);
    assert!(verify_byte_buffer(&f, ALLOWED).is_ok());
}

#[test]
fn unsuccessful_second_growth_keeps_existing_byte_on_both_branches() {
    let mut f = basic();
    f.blocks[1].ops.insert(
        1,
        Op::ReserveTo {
            owner: 0,
            capacity: V::U64(7),
            success: 1,
        },
    );
    f.blocks[1].exit = Exit::Branch {
        condition: V::Local(1),
        then_block: 3,
        else_block: 4,
    };
    f.blocks.extend([
        Block {
            ops: vec![],
            exit: Exit::Return(Some(V::Local(2))),
        },
        Block {
            ops: vec![],
            exit: Exit::Return(Some(V::Local(2))),
        },
    ]);
    assert_eq!(
        verify_byte_buffer(&f, ALLOWED).unwrap().observed_returns(),
        ALLOWED
    );
    // The branch that represents a failed grow must be independently checked.
    f.blocks[4].exit = ret(55);
    assert!(matches!(
        verify_byte_buffer(&f, ALLOWED),
        Err(E::UnexpectedReturn { block: 4, .. })
    ));
}
