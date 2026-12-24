use rable_mir::byte_buffer::{Block, BufferFunction, Exit, LocalType, Op, Operand};
use rable_semantics::byte_buffer_cfg::{Fault, Rejected, Stop, Value, explore_closed_multi};
use rable_semantics::byte_vec;

fn block(ops: Vec<Op>, exit: Exit) -> Block {
    Block { ops, exit }
}
fn branch(ops: Vec<Op>, condition: usize, then_block: usize, else_block: usize) -> Block {
    block(
        ops,
        Exit::Branch {
            condition: Operand::Local(condition),
            then_block,
            else_block,
        },
    )
}
fn ret(ops: Vec<Op>, value: Operand) -> Block {
    block(ops, Exit::Return(Some(value)))
}
fn f(blocks: Vec<Block>) -> BufferFunction {
    BufferFunction {
        locals: vec![
            LocalType::Owner,
            LocalType::Bool,
            LocalType::Owner,
            LocalType::U64,
            LocalType::U8,
        ],
        params: vec![],
        return_type: Some(LocalType::U8),
        entry: 0,
        blocks,
    }
}
fn start(payload: u8) -> Vec<Op> {
    vec![
        Op::Empty { owner: 0 },
        Op::ReserveTo {
            owner: 0,
            capacity: Operand::U64(2),
            success: 1,
        },
        Op::Push {
            owner: 0,
            byte: Operand::U8(payload),
            success: 1,
        },
    ]
}

#[test]
fn guarded_conversion_has_exact_ordinary_allocation_outcomes() {
    let mut ops = start(0xff);
    ops.push(Op::Utf8Valid { owner: 0, dest: 1 });
    let function = f(vec![
        branch(ops, 1, 1, 2),
        ret(
            vec![
                Op::IntoText { owner: 0 },
                Op::Len { owner: 0, dest: 3 },
                Op::Drop { owner: 0 },
            ],
            Operand::U8(0),
        ),
        ret(vec![Op::Drop { owner: 0 }], Operand::U8(1)),
    ]);
    let result = explore_closed_multi(&function, 100).unwrap();
    // Successful allocation produces invalid raw data -> false branch.
    // Denial leaves an empty valid prefix -> true branch, mode changes.
    assert_eq!(result.normal_paths(), 2);
    assert_eq!(
        result.complete_normal_returns(),
        Some(&[Value::U8(1), Value::U8(0)][..])
    );
}

#[test]
fn accepting_one_trace_does_not_hide_unchecked_malformed_conversion() {
    let mut ops = start(0xff);
    ops.extend([Op::IntoText { owner: 0 }, Op::Drop { owner: 0 }]);
    let result = explore_closed_multi(&f(vec![ret(ops, Operand::U8(7))]), 100).unwrap();
    assert_eq!(result.observed_returns(), &[Value::U8(7)]);
    assert_eq!(result.normal_paths(), 1);
    assert_eq!(result.complete_normal_returns(), None);
    assert_eq!(result.stopped().len(), 1);
    assert_eq!(
        result.stopped()[0].reason,
        Stop::Fault(Fault::Memory(byte_vec::Fault::InvalidUtf8))
    );
}

#[test]
fn reverse_retag_permits_raw_mutation_on_each_allocation_arm() {
    let mut ops = start(b'x');
    ops.extend([
        Op::IntoText { owner: 0 },
        Op::Len { owner: 0, dest: 3 },
        Op::IntoBytes { owner: 0 },
        Op::Push {
            owner: 0,
            byte: Operand::U8(0xff),
            success: 1,
        },
        Op::Utf8Valid { owner: 0, dest: 1 },
    ]);
    let function = f(vec![
        branch(ops, 1, 1, 2),
        ret(vec![Op::Drop { owner: 0 }], Operand::U8(0)),
        ret(vec![Op::Drop { owner: 0 }], Operand::U8(1)),
    ]);
    let result = explore_closed_multi(&function, 100).unwrap();
    assert_eq!(result.normal_paths(), 2);
    assert_eq!(
        result.complete_normal_returns(),
        Some(&[Value::U8(1), Value::U8(0)][..])
    );
}

#[test]
fn text_peer_does_not_change_raw_owner_mode_or_validate_another_prefix() {
    let mut ops = start(0xff);
    ops.extend([
        Op::Empty { owner: 2 },
        Op::IntoText { owner: 2 },
        Op::Len { owner: 2, dest: 3 },
        Op::Utf8Valid { owner: 0, dest: 1 },
        Op::Drop { owner: 2 },
    ]);
    let function = f(vec![
        branch(ops, 1, 1, 2),
        ret(vec![Op::Drop { owner: 0 }], Operand::U8(0)),
        ret(vec![Op::Drop { owner: 0 }], Operand::U8(1)),
    ]);
    let result = explore_closed_multi(&function, 100).unwrap();
    assert_eq!(result.normal_paths(), 2);
    assert_eq!(
        result.complete_normal_returns(),
        Some(&[Value::U8(1), Value::U8(0)][..])
    );
}

#[test]
fn typestate_structural_checks_reject_raw_text_mutation_and_wrong_mode_joins() {
    for bad in [
        Op::ReserveTo {
            owner: 0,
            capacity: Operand::U64(0),
            success: 1,
        },
        Op::Push {
            owner: 0,
            byte: Operand::U8(7),
            success: 1,
        },
        Op::Utf8Valid { owner: 0, dest: 1 },
        Op::IntoText { owner: 0 },
    ] {
        let function = f(vec![ret(
            vec![
                Op::Empty { owner: 0 },
                Op::IntoText { owner: 0 },
                bad,
                Op::Drop { owner: 0 },
            ],
            Operand::U8(1),
        )]);
        assert!(matches!(
            explore_closed_multi(&function, 100),
            Err(Rejected::Structural(_))
        ));
    }
    let function = f(vec![
        branch(
            vec![
                Op::Empty { owner: 0 },
                Op::ReserveTo {
                    owner: 0,
                    capacity: Operand::U64(1),
                    success: 1,
                },
            ],
            1,
            1,
            2,
        ),
        block(vec![Op::IntoText { owner: 0 }], Exit::Goto(3)),
        block(vec![], Exit::Goto(3)),
        ret(vec![Op::Drop { owner: 0 }], Operand::U8(1)),
    ]);
    assert!(matches!(
        explore_closed_multi(&function, 100),
        Err(Rejected::Structural(_))
    ));
}
