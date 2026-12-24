use rable_logic::{ByteBufferError as E, verify_byte_buffer, verify_byte_buffer_multi};
use rable_mir::byte_buffer::{Block, BufferFunction, Exit, LocalType as T, Op, Operand as V};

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
fn block(ops: Vec<Op>, exit: Exit) -> Block {
    Block { ops, exit }
}
fn drop_all() -> Vec<Op> {
    (0..4).map(|owner| Op::Drop { owner }).collect()
}

fn one(seq: &[u8], expected: bool, capacity: u64) -> BufferFunction {
    let mut pushes: Vec<_> = seq
        .iter()
        .copied()
        .map(|byte| Op::Push {
            owner: 0,
            byte: V::U8(byte),
            success: 2,
        })
        .collect();
    pushes.extend([
        Op::Utf8Valid { owner: 0, dest: 2 },
        Op::Eq {
            dest: 2,
            left: V::Local(2),
            right: V::Bool(expected),
        },
    ]);
    BufferFunction {
        locals: vec![T::Owner, T::Bool, T::Bool],
        params: vec![],
        return_type: Some(T::U8),
        entry: 0,
        blocks: vec![
            block(
                vec![
                    Op::Empty { owner: 0 },
                    Op::ReserveTo {
                        owner: 0,
                        capacity: V::U64(capacity),
                        success: 1,
                    },
                ],
                branch(1, 1, 2),
            ),
            block(pushes, branch(2, 3, 4)),
            // Allocation denial must leave an empty valid buffer. Return 2
            // only if the independent checker observes that exact state.
            block(vec![Op::Utf8Valid { owner: 0, dest: 2 }], branch(2, 5, 4)),
            block(vec![Op::Drop { owner: 0 }], ret(0)),
            block(vec![Op::Drop { owner: 0 }], ret(99)),
            block(vec![Op::Drop { owner: 0 }], ret(2)),
        ],
    }
}
const ALLOWED: &[Option<V>] = &[Some(V::U8(0)), Some(V::U8(2))];

#[test]
fn utf8_checks_only_initialized_bytes_and_exact_predicate() {
    let cases: &[(&[u8], bool)] = &[
        (&[], true),
        (&[0x41, 0], true),
        (&[0xc2, 0xa2], true),
        (&[0xf4, 0x8f, 0xbf, 0xbf], true),
        (&[0xe0, 0x9f, 0xbf], false),
        (&[0xed, 0xa0, 0x80], false),
        (&[0xf4, 0x90, 0x80, 0x80], false),
        (&[0xe2, 0x82], false),
        (&[0xc0, 0xaf], false),
        (&[0x61, 0x80], false),
    ];
    for &(seq, expected) in cases {
        let f = one(seq, expected, 16);
        let proof = verify_byte_buffer(&f, ALLOWED).unwrap();
        assert_eq!(proof.normal_paths(), 2);
        let reference = rable_semantics::byte_buffer_cfg::explore_closed(&f, 65_536).unwrap();
        proof.check_reference_observations(&reference).unwrap();
        // Falsifying the expected predicate must reject the successful
        // allocation path, even though its denied sibling is valid.
        let wrong = one(seq, !expected, 16);
        assert!(
            matches!(
                verify_byte_buffer(&wrong, ALLOWED),
                Err(E::UnexpectedReturn {
                    actual: Some(V::U8(99)),
                    ..
                })
            ),
            "{seq:x?}"
        );
    }
}

#[test]
fn validating_four_owners_does_not_change_anyones_prefix() {
    let seqs: &[&[u8]] = &[&[0xc2, 0xa2], &[0xed, 0xa0, 0x80], &[], &[0x61, 0, 0x62]];
    let mut locals = vec![T::Owner; 4];
    locals.extend([T::Bool; 4]);
    locals.extend([T::Bool, T::U64, T::U8]);
    let mut init = Vec::new();
    for (owner, seq) in seqs.iter().enumerate() {
        init.extend([
            Op::Empty { owner },
            Op::ReserveTo {
                owner,
                capacity: V::U64(16),
                success: 4 + owner,
            },
        ]);
        for byte in *seq {
            init.push(Op::Push {
                owner,
                byte: V::U8(*byte),
                success: 8,
            });
        }
    }
    let mut blocks = vec![block(init, Exit::Goto(1))];
    // Two checks per owner, after other owners have already been validated.
    // Success branches read exact initialized byte (if any) and length;
    // denied branches check the empty buffer is valid and length zero.
    let bad = 21;
    let ok = 20;
    for (owner, seq) in seqs.iter().enumerate() {
        let b = 1 + 4 * owner;
        let next = if owner == 3 { 17 } else { b + 4 };
        blocks.push(block(vec![], branch(4 + owner, b + 1, b + 3)));
        blocks.push(block(
            vec![
                Op::Utf8Valid { owner, dest: 8 },
                Op::Eq {
                    dest: 8,
                    left: V::Local(8),
                    right: V::Bool(owner != 1),
                },
            ],
            branch(8, b + 2, bad),
        ));
        blocks.push(block(
            vec![
                Op::Len { owner, dest: 9 },
                Op::Eq {
                    dest: 8,
                    left: V::Local(9),
                    right: V::U64(seq.len() as u64),
                },
            ],
            branch(8, next, bad),
        ));
        blocks.push(block(
            vec![Op::Utf8Valid { owner, dest: 8 }],
            branch(8, next, bad),
        ));
    }
    // Read owner 0 after inspecting all four to ensure observation never
    // consumed/rewrote that buffer; skip if its allocation was denied.
    blocks.extend([
        block(vec![], branch(4, 18, ok)),
        block(
            vec![
                Op::At {
                    owner: 0,
                    index: V::U64(1),
                    dest: 10,
                },
                Op::Eq {
                    dest: 8,
                    left: V::Local(10),
                    right: V::U8(0xa2),
                },
            ],
            branch(8, ok, bad),
        ),
        block(vec![], Exit::Goto(ok)), // unreachable but structurally valid filler
        block(drop_all(), ret(0)),
        block(drop_all(), ret(99)),
    ]);
    let f = BufferFunction {
        locals,
        params: vec![],
        return_type: Some(T::U8),
        entry: 0,
        blocks,
    };
    let allowed = [Some(V::U8(0))];
    let proof = verify_byte_buffer_multi(&f, &allowed).unwrap();
    assert_eq!(proof.normal_paths(), 16);
    let reference = rable_semantics::byte_buffer_cfg::explore_closed_multi(&f, 65_536).unwrap();
    proof.check_reference_observations(&reference).unwrap();
    let mut wrong = f;
    wrong.blocks[6].ops[1] = Op::Eq {
        dest: 8,
        left: V::Local(8),
        right: V::Bool(true),
    };
    assert!(matches!(
        verify_byte_buffer_multi(&wrong, &allowed),
        Err(E::UnexpectedReturn {
            actual: Some(V::U8(99)),
            ..
        })
    ));
}

#[test]
fn scanner_work_consumes_the_existing_path_budget() {
    let mut f = one(&[], true, 1024);
    // One legal reservation forks success and denial; on success, 500
    // initialized ASCII bytes and repeated checks consume >65k path work.
    let mut expanded = Vec::new();
    for _ in 0..500 {
        expanded.push(Op::Push {
            owner: 0,
            byte: V::U8(b'a'),
            success: 2,
        });
    }
    for _ in 0..150 {
        expanded.push(Op::Utf8Valid { owner: 0, dest: 2 });
    }
    f.blocks[1].ops = expanded;
    assert!(matches!(
        verify_byte_buffer(&f, ALLOWED),
        Err(E::ResourceLimit)
    ));
}
