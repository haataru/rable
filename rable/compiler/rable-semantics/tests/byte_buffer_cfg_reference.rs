use rable_mir::byte_buffer::{Block, BufferFunction, Exit, LocalType, Op, Operand};
use rable_mir::ownership::cfg::Location;
use rable_semantics::byte_buffer_cfg::{Fault, Rejected, Stop, Value, explore_closed};
use rable_semantics::byte_vec::{self, CAPACITY_LIMIT, Inconclusive};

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
fn reserve(n: u64) -> Op {
    Op::ReserveTo {
        owner: 0,
        capacity: Operand::U64(n),
        success: 1,
    }
}
fn push(x: u8) -> Op {
    Op::Push {
        owner: 0,
        byte: Operand::U8(x),
        success: 1,
    }
}
fn ret(ops: Vec<Op>, value: Operand) -> Block {
    block(ops, Exit::Return(Some(value)))
}
fn base(return_type: LocalType, blocks: Vec<Block>) -> BufferFunction {
    BufferFunction {
        locals: vec![
            LocalType::Owner,
            LocalType::Bool,
            LocalType::U64,
            LocalType::U8,
        ],
        params: vec![],
        return_type: Some(return_type),
        entry: 0,
        blocks,
    }
}

#[test]
fn branches_return_byte_or_explicit_fallback() {
    let f = base(
        LocalType::U8,
        vec![
            branch(vec![Op::Empty { owner: 0 }, reserve(1)], 1, 2),
            branch(vec![push(203)], 3, 4),
            ret(vec![Op::Drop { owner: 0 }], Operand::U8(7)),
            ret(
                vec![
                    Op::At {
                        owner: 0,
                        index: Operand::U64(0),
                        dest: 3,
                    },
                    Op::Drop { owner: 0 },
                ],
                Operand::Local(3),
            ),
            // Full push is not feasible after a successful reserve of one.
            ret(vec![Op::Drop { owner: 0 }], Operand::U8(9)),
        ],
    );
    let result = explore_closed(&f, 100).unwrap();
    assert_eq!(
        result.complete_normal_returns(),
        Some(&[Value::U8(203), Value::U8(7)][..])
    );
    assert_eq!(result.normal_paths(), 2);
    assert!(result.stopped().is_empty());
}

#[test]
fn every_failed_reserve_branch_must_be_accounted_for() {
    let f = base(
        LocalType::U8,
        vec![ret(
            vec![
                Op::Empty { owner: 0 },
                reserve(1),
                push(5),
                Op::At {
                    owner: 0,
                    index: Operand::U64(0),
                    dest: 3,
                },
                Op::Drop { owner: 0 },
            ],
            Operand::Local(3),
        )],
    );
    let result = explore_closed(&f, 100).unwrap();
    assert_eq!(result.observed_returns(), &[Value::U8(5)]);
    assert_eq!(result.normal_paths(), 1);
    assert_eq!(result.complete_normal_returns(), None);
    assert_eq!(result.stopped().len(), 1);
    assert_eq!(
        result.stopped()[0].reason,
        Stop::Fault(Fault::Memory(byte_vec::Fault::IndexOutsidePrefix))
    );
    assert_eq!(
        result.stopped()[0].location,
        Location::Event { block: 0, index: 3 }
    );
    // If the budget reaches only the successful path, that is still partial.
    let partial = explore_closed(&f, 7).unwrap();
    assert_eq!(partial.observed_returns(), &[Value::U8(5)]);
    assert_eq!(partial.complete_normal_returns(), None);
    assert_eq!(
        partial.stopped()[0].reason,
        Stop::Inconclusive(Inconclusive::Fuel)
    );
}

#[test]
fn repeated_reserve_only_forks_when_a_real_host_call_is_needed() {
    let f = base(
        LocalType::Bool,
        vec![ret(
            vec![
                Op::Empty { owner: 0 },
                reserve(1),
                reserve(1),
                Op::Drop { owner: 0 },
            ],
            Operand::Local(1),
        )],
    );
    let result = explore_closed(&f, 100).unwrap();
    // Available first -> no-op second. Denied first -> Available or Denied second.
    assert_eq!(result.normal_paths(), 3);
    assert_eq!(
        result.complete_normal_returns(),
        Some(&[Value::Bool(true), Value::Bool(false)][..])
    );
}

#[test]
fn deterministic_resource_rejection_does_not_invent_host_branches() {
    let f = base(
        LocalType::U64,
        vec![
            branch(
                vec![
                    Op::Empty { owner: 0 },
                    reserve(0),
                    reserve(CAPACITY_LIMIT + 1),
                ],
                1,
                2,
            ),
            ret(vec![Op::Drop { owner: 0 }], Operand::U64(9)),
            ret(
                vec![
                    push(4),
                    Op::Len { owner: 0, dest: 2 },
                    Op::Drop { owner: 0 },
                ],
                Operand::Local(2),
            ),
        ],
    );
    let result = explore_closed(&f, 100).unwrap();
    assert_eq!(result.normal_paths(), 1);
    assert_eq!(result.complete_normal_returns(), Some(&[Value::U64(0)][..]));
}

#[test]
fn values_are_exact_typed_operands_and_return_observations_are_deduplicated() {
    let mut f = base(
        LocalType::U64,
        vec![
            block(
                vec![
                    Op::Empty { owner: 0 },
                    Op::Assign {
                        dest: 2,
                        value: Operand::U64(1),
                    },
                    Op::ReserveTo {
                        owner: 0,
                        capacity: Operand::Local(2),
                        success: 1,
                    },
                ],
                Exit::Goto(1),
            ),
            ret(
                vec![
                    Op::Drop { owner: 0 },
                    Op::Assign {
                        dest: 2,
                        value: Operand::U64(u64::MAX),
                    },
                ],
                Operand::Local(2),
            ),
        ],
    );
    let result = explore_closed(&f, 100).unwrap();
    assert_eq!(result.normal_paths(), 2);
    assert_eq!(
        result.complete_normal_returns(),
        Some(&[Value::U64(u64::MAX)][..])
    );
    f.return_type = None;
    f.blocks[1].exit = Exit::Return(None);
    assert_eq!(
        explore_closed(&f, 100).unwrap().complete_normal_returns(),
        Some(&[Value::Unit][..])
    );
}

#[test]
fn structural_validation_and_profile_checks_are_separate_from_execution() {
    let mut f = base(
        LocalType::Bool,
        vec![ret(vec![Op::Empty { owner: 0 }], Operand::Bool(true))],
    );
    assert!(matches!(
        explore_closed(&f, 100),
        Err(Rejected::Structural(_))
    ));
    f.blocks[0].ops.push(Op::Drop { owner: 0 });
    f.params.push(2);
    assert_eq!(explore_closed(&f, 100), Err(Rejected::OpenFunction));
    f.params.clear();
    f.blocks.push(block(vec![], Exit::Goto(1)));
    assert_eq!(explore_closed(&f, 100), Err(Rejected::Cyclic)); // even dead blocks
    f.blocks[1].exit = Exit::Goto(99);
    assert!(matches!(
        explore_closed(&f, 100),
        Err(Rejected::Structural(_))
    ));
}

#[test]
fn ownerless_function_and_global_fuel_bound() {
    let f = BufferFunction {
        locals: vec![],
        params: vec![],
        return_type: None,
        entry: 0,
        blocks: vec![block(vec![], Exit::Return(None))],
    };
    let result = explore_closed(&f, 0).unwrap();
    assert!(result.observed_returns().is_empty());
    assert_eq!(result.complete_normal_returns(), None);
    assert_eq!(result.visited(), 0);
    assert_eq!(
        result.stopped()[0].reason,
        Stop::Inconclusive(Inconclusive::Fuel)
    );
    let result = explore_closed(&f, 1).unwrap();
    assert_eq!(result.complete_normal_returns(), Some(&[Value::Unit][..]));
    assert_eq!(result.visited(), 1);
}

#[test]
fn reachable_cycle_rejected_even_with_fuel() {
    let f = BufferFunction {
        locals: vec![],
        params: vec![],
        return_type: None,
        entry: 0,
        blocks: vec![block(vec![], Exit::Goto(0))],
    };
    assert_eq!(explore_closed(&f, 10), Err(Rejected::Cyclic));
}
