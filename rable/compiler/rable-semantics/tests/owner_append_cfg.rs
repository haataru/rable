use rable_mir::byte_buffer::{Block, BufferFunction, Exit, LocalType, Op, Operand};
use rable_semantics::byte_buffer_cfg::{Rejected, Value, explore_closed_multi};

fn block(ops: Vec<Op>, exit: Exit) -> Block {
    Block { ops, exit }
}
fn branch(ops: Vec<Op>, then_block: usize, else_block: usize) -> Block {
    block(
        ops,
        Exit::Branch {
            condition: Operand::Local(1),
            then_block,
            else_block,
        },
    )
}
fn ret(ops: Vec<Op>, value: Operand) -> Block {
    block(ops, Exit::Return(Some(value)))
}
fn drops() -> Vec<Op> {
    vec![Op::Drop { owner: 2 }, Op::Drop { owner: 0 }]
}
fn function(return_type: LocalType, blocks: Vec<Block>) -> BufferFunction {
    BufferFunction {
        locals: vec![
            LocalType::Owner,
            LocalType::Bool,
            LocalType::Owner,
            LocalType::U8,
            LocalType::U8,
        ],
        params: vec![],
        return_type: Some(return_type),
        entry: 0,
        blocks,
    }
}
fn reserve(owner: usize, cap: u64) -> Op {
    Op::ReserveTo {
        owner,
        capacity: Operand::U64(cap),
        success: 1,
    }
}
fn push(owner: usize, byte: u8) -> Op {
    Op::Push {
        owner,
        byte: Operand::U8(byte),
        success: 1,
    }
}
fn append() -> Op {
    Op::AppendOwner {
        dst: 0,
        src: 2,
        success: 1,
    }
}

#[test]
fn append_forks_only_when_required_growth_is_needed() {
    // A and B have four initial reserve outcomes. A success+B success and
    // A denial+B success both need a third reservation; B denial is empty
    // and therefore never forks append. Exactly six leaves.
    let f = function(
        LocalType::Bool,
        vec![ret(
            vec![
                Op::Empty { owner: 0 },
                Op::Empty { owner: 2 },
                reserve(0, 1),
                push(0, 11),
                reserve(2, 1),
                push(2, 22),
                append(),
                Op::Drop { owner: 2 },
                Op::Drop { owner: 0 },
            ],
            Operand::Local(1),
        )],
    );
    let result = explore_closed_multi(&f, 100).unwrap();
    assert_eq!(result.normal_paths(), 6);
    let returns = result.complete_normal_returns().unwrap();
    assert_eq!(returns.len(), 2);
    assert!(returns.contains(&Value::Bool(true)));
    assert!(returns.contains(&Value::Bool(false)));
    let partial = explore_closed_multi(&f, 1).unwrap();
    assert_eq!(partial.complete_normal_returns(), None);
}

#[test]
fn successful_append_copies_source_bytes_and_retains_source_after_growth() {
    let f = function(
        LocalType::U8,
        vec![
            branch(
                vec![
                    Op::Empty { owner: 0 },
                    Op::Empty { owner: 2 },
                    reserve(0, 1),
                ],
                1,
                5,
            ),
            branch(vec![push(0, 11), reserve(2, 1)], 2, 5),
            branch(vec![push(2, 22), append()], 3, 5),
            branch(
                vec![
                    Op::At {
                        owner: 0,
                        index: Operand::U64(0),
                        dest: 3,
                    },
                    Op::Eq {
                        dest: 1,
                        left: Operand::Local(3),
                        right: Operand::U8(11),
                    },
                ],
                4,
                6,
            ),
            branch(
                vec![
                    Op::At {
                        owner: 0,
                        index: Operand::U64(1),
                        dest: 3,
                    },
                    Op::At {
                        owner: 2,
                        index: Operand::U64(0),
                        dest: 4,
                    },
                    Op::Eq {
                        dest: 1,
                        left: Operand::Local(3),
                        right: Operand::Local(4),
                    },
                ],
                7,
                6,
            ),
            ret(drops(), Operand::U8(0)),
            ret(drops(), Operand::U8(99)),
            ret(drops(), Operand::Local(3)),
        ],
    );
    let result = explore_closed_multi(&f, 1000).unwrap();
    assert_eq!(result.normal_paths(), 4); // A deny, B deny, append deny, success
    let returns = result.complete_normal_returns().unwrap();
    assert_eq!(returns, &[Value::U8(22), Value::U8(0)]);
}

#[test]
fn text_concat_and_reverse_conversion_remain_valid_on_every_path() {
    let f = function(
        LocalType::Bool,
        vec![ret(
            vec![
                Op::Empty { owner: 0 },
                Op::Empty { owner: 2 },
                reserve(0, 1),
                push(0, 0x61),
                reserve(2, 1),
                push(2, 0),
                Op::IntoText { owner: 0 },
                Op::IntoText { owner: 2 },
                append(),
                Op::IntoBytes { owner: 0 },
                Op::Utf8Valid { owner: 0, dest: 1 },
                Op::Drop { owner: 0 },
                Op::Drop { owner: 2 },
            ],
            Operand::Local(1),
        )],
    );
    let result = explore_closed_multi(&f, 100).unwrap();
    assert_eq!(result.normal_paths(), 6);
    assert_eq!(
        result.complete_normal_returns(),
        Some(&[Value::Bool(true)][..])
    );
}

#[test]
fn empty_source_never_forks_regardless_of_other_reservations() {
    let f = function(
        LocalType::Bool,
        vec![ret(
            vec![
                Op::Empty { owner: 0 },
                Op::Empty { owner: 2 },
                reserve(0, 1),
                push(0, 1),
                append(),
                Op::Drop { owner: 0 },
                Op::Drop { owner: 2 },
            ],
            Operand::Local(1),
        )],
    );
    let result = explore_closed_multi(&f, 100).unwrap();
    assert_eq!(result.normal_paths(), 2);
    assert_eq!(
        result.complete_normal_returns(),
        Some(&[Value::Bool(true)][..])
    );
}

#[test]
fn malformed_owners_aliases_and_mixed_text_state_reject_before_execution() {
    for invalid in [
        vec![
            Op::Empty { owner: 0 },
            Op::AppendOwner {
                dst: 0,
                src: 0,
                success: 1,
            },
            Op::Drop { owner: 0 },
        ],
        vec![
            Op::Empty { owner: 0 },
            Op::AppendOwner {
                dst: 0,
                src: 2,
                success: 1,
            },
            Op::Drop { owner: 0 },
        ],
        vec![
            Op::Empty { owner: 0 },
            Op::Empty { owner: 2 },
            Op::IntoText { owner: 2 },
            append(),
            Op::Drop { owner: 0 },
            Op::Drop { owner: 2 },
        ],
    ] {
        let f = function(LocalType::Bool, vec![ret(invalid, Operand::Local(1))]);
        assert!(matches!(
            explore_closed_multi(&f, 100),
            Err(Rejected::Structural(_))
        ));
    }
}
