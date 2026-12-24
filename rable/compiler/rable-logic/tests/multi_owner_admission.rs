use rable_logic::{ByteBufferError as E, verify_byte_buffer, verify_byte_buffer_multi};
use rable_mir::byte_buffer::{
    Block, BufferFunction, Exit, LocalType as T, MAX_OWNERS, Op, Operand as V,
};

fn ret(n: u8) -> Exit {
    Exit::Return(Some(V::U8(n)))
}
fn jump(to: usize) -> Exit {
    Exit::Goto(to)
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
fn push(owner: usize, value: u8, success: usize) -> Op {
    Op::Push {
        owner,
        byte: V::U8(value),
        success,
    }
}
fn block(ops: Vec<Op>, exit: Exit) -> Block {
    Block { ops, exit }
}

fn four() -> BufferFunction {
    // All four live simultaneously, each gets an independent reserve
    // outcome, appends its own distinct byte only on successful reserve.
    let mut locals = vec![T::Owner; MAX_OWNERS];
    locals.extend(vec![T::Bool; MAX_OWNERS]); // one status per owner
    locals.extend([T::Bool, T::U8, T::U64]); // comparison/push flag, read value, length
    let eq = 8;
    let value = 9;
    let len = 10;
    let mut ops = Vec::new();
    for owner in 0..MAX_OWNERS {
        ops.extend([
            Op::Empty { owner },
            reserve(owner, (owner + 1) as u64, owner + 4),
            push(owner, 42 + owner as u8, eq),
        ]);
    }
    // block 1+3*n: choose based on n's original reserve status.
    // Success: verify exact own byte. Failure: initialized length must be 0.
    // Both branch to n+1 on success, otherwise a disallowed cleanup return.
    let ok = 13;
    let bad = 14;
    let mut blocks = vec![block(ops, jump(1))];
    for owner in 0..MAX_OWNERS {
        let start = 1 + 3 * owner;
        let next = if owner + 1 == MAX_OWNERS {
            ok
        } else {
            start + 3
        };
        blocks.push(block(vec![], branch(owner + 4, start + 1, start + 2)));
        blocks.push(block(
            vec![
                Op::At {
                    owner,
                    index: V::U64(0),
                    dest: value,
                },
                Op::Eq {
                    dest: eq,
                    left: V::Local(value),
                    right: V::U8(42 + owner as u8),
                },
            ],
            branch(eq, next, bad),
        ));
        blocks.push(block(
            vec![
                Op::Len { owner, dest: len },
                Op::Eq {
                    dest: eq,
                    left: V::Local(len),
                    right: V::U64(0),
                },
            ],
            branch(eq, next, bad),
        ));
    }
    let cleanup: Vec<_> = (0..MAX_OWNERS)
        .rev()
        .map(|owner| Op::Drop { owner })
        .collect();
    blocks.extend([block(cleanup.clone(), ret(0)), block(cleanup, ret(99))]);
    BufferFunction {
        locals,
        params: vec![],
        return_type: Some(T::U8),
        entry: 0,
        blocks,
    }
}

const EXPECTED: &[Option<V>] = &[Some(V::U8(0))];

#[test]
fn four_owners_have_independent_failure_and_success_frames() {
    let f = four();
    // Existing entrypoint remains strictly single-owner.
    assert!(matches!(
        verify_byte_buffer(&f, EXPECTED),
        Err(E::Structural(_))
    ));
    let proof = verify_byte_buffer_multi(&f, EXPECTED).unwrap();
    assert_eq!(proof.function(), &f);
    assert_eq!(proof.normal_paths(), 16);
    assert_eq!(proof.observed_returns(), EXPECTED);
}

#[test]
fn reading_wrong_buffer_or_wrong_initialized_index_is_not_admitted() {
    let mut f = four();
    // Read owner 1 while checking the successful reserve of owner 0.
    f.blocks[2].ops[0] = Op::At {
        owner: 1,
        index: V::U64(0),
        dest: 9,
    };
    // All-success path produces byte 43 instead of 42.
    assert!(matches!(
        verify_byte_buffer_multi(&f, EXPECTED),
        Err(E::UnexpectedReturn {
            actual: Some(V::U8(99)),
            ..
        })
    ));
    f = four();
    f.blocks[5].ops[0] = Op::At {
        owner: 1,
        index: V::U64(1),
        dest: 9,
    };
    // Capacity 2 but initialized only 1.
    assert!(matches!(
        verify_byte_buffer_multi(&f, EXPECTED),
        Err(E::OutOfBounds {
            initialized: 1,
            index: 1,
            ..
        })
    ));
}

#[test]
fn all_owners_require_cleanup_and_lifecycle_separation() {
    let mut f = four();
    f.blocks[13].ops.pop();
    assert!(matches!(
        verify_byte_buffer_multi(&f, EXPECTED),
        Err(E::Structural(_))
    ));
    f = four();
    f.blocks[0].ops.insert(1, Op::Empty { owner: 0 });
    assert!(matches!(
        verify_byte_buffer_multi(&f, EXPECTED),
        Err(E::Structural(_))
    ));
    f = four();
    f.locals.push(T::Owner);
    assert!(matches!(
        verify_byte_buffer_multi(&f, EXPECTED),
        Err(E::Structural(_))
    ));
}

#[test]
fn reusing_one_owner_does_not_change_other_owner_or_revive_old_bytes() {
    let mut f = four();
    // Replace the ordinary cleanup: retire and recreate owner 3, then
    // verify its new logical allocation is empty while others stay alive.
    f.blocks[13].ops = vec![
        Op::Drop { owner: 3 },
        Op::Empty { owner: 3 },
        Op::Len { owner: 3, dest: 10 },
        Op::Eq {
            dest: 8,
            left: V::Local(10),
            right: V::U64(0),
        },
    ];
    f.blocks[13].exit = branch(8, 15, 14);
    f.blocks.push(block(
        vec![
            Op::Len { owner: 0, dest: 10 },
            Op::Eq {
                dest: 8,
                left: V::Local(10),
                right: V::U64(1),
            },
        ],
        branch(8, 16, 17),
    ));
    // Validate the frame of owner 0 against its saved reserve status.
    f.blocks.push(block(vec![], branch(4, 18, 14)));
    f.blocks.push(block(vec![], branch(4, 14, 18)));
    let cleanup = (0..MAX_OWNERS)
        .rev()
        .map(|owner| Op::Drop { owner })
        .collect();
    f.blocks.push(block(cleanup, ret(0)));
    let proof = verify_byte_buffer_multi(&f, EXPECTED).unwrap();
    assert_eq!(proof.normal_paths(), 16);
    f.blocks[13].ops.insert(
        2,
        Op::At {
            owner: 3,
            index: V::U64(0),
            dest: 9,
        },
    );
    assert!(matches!(
        verify_byte_buffer_multi(&f, EXPECTED),
        Err(E::OutOfBounds { initialized: 0, .. })
    ));
}
#[test]
fn independent_reference_agrees_on_four_owner_paths_and_deterministic_denial() {
    use rable_semantics::byte_buffer_cfg::explore_closed_multi;
    let mut f = four();
    let proof = verify_byte_buffer_multi(&f, EXPECTED).unwrap();
    let reference = explore_closed_multi(&f, 65_536).unwrap();
    assert_eq!(reference.normal_paths(), 16);
    proof.check_reference_observations(&reference).unwrap();

    // Owner 1 cannot reserve an over-profile capacity; remaining owners
    // retain both outcomes, so exact path count halves to eight.
    f.blocks[0].ops[4] = reserve(1, u64::MAX, 5);
    let proof = verify_byte_buffer_multi(&f, EXPECTED).unwrap();
    let reference = explore_closed_multi(&f, 65_536).unwrap();
    assert_eq!(proof.normal_paths(), 8);
    proof.check_reference_observations(&reference).unwrap();
}
