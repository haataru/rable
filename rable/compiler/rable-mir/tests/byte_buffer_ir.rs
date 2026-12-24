use rable_mir::byte_buffer::{
    Block, BufferFunction, Diagnostic, Exit, Issue, LocalType, Op, Operand, check,
};
use rable_mir::ownership::{
    OwnershipError,
    cfg::{Issue as LoanIssue, Location},
};

fn function(locals: Vec<LocalType>, params: Vec<usize>, blocks: Vec<Block>) -> BufferFunction {
    BufferFunction {
        locals,
        params,
        return_type: None,
        entry: 0,
        blocks,
    }
}

fn block(ops: Vec<Op>, exit: Exit) -> Block {
    Block { ops, exit }
}
fn ret(ops: Vec<Op>) -> Block {
    block(ops, Exit::Return(None))
}
fn go(ops: Vec<Op>, target: usize) -> Block {
    block(ops, Exit::Goto(target))
}
fn branch(ops: Vec<Op>, condition: Operand, then_block: usize, else_block: usize) -> Block {
    block(
        ops,
        Exit::Branch {
            condition,
            then_block,
            else_block,
        },
    )
}
fn event(block: usize, index: usize, issue: Issue) -> Result<(), Diagnostic> {
    Err(Diagnostic {
        location: Location::Event { block, index },
        issue,
    })
}
fn owned(e: OwnershipError) -> Issue {
    Issue::Ownership(LoanIssue::Ownership(e))
}
fn owner_ops() -> Vec<Op> {
    vec![
        Op::Empty { owner: 0 },
        Op::ReserveTo {
            owner: 0,
            capacity: Operand::U64(16),
            success: 1,
        },
        Op::Push {
            owner: 0,
            byte: Operand::U8(42),
            success: 1,
        },
        Op::Len { owner: 0, dest: 2 },
        Op::At {
            owner: 0,
            index: Operand::U64(0),
            dest: 3,
        },
        Op::Drop { owner: 0 },
    ]
}

#[test]
fn structural_check_initializes_status_and_result_slots() {
    // At bounds are NOT proven by structural checking. The logic stage must
    // reason about reserve and push success before any native admission.
    let mut f = function(
        vec![
            LocalType::Owner,
            LocalType::Bool,
            LocalType::U64,
            LocalType::U8,
        ],
        vec![],
        vec![block(owner_ops(), Exit::Return(Some(Operand::Local(3))))],
    );
    f.return_type = Some(LocalType::U8);
    check(&f).unwrap();
    f.blocks[0].ops.remove(4);
    assert_eq!(
        check(&f),
        Err(Diagnostic {
            location: Location::Terminator(0),
            issue: Issue::UninitializedScalar
        })
    );
}

#[test]
fn owner_cannot_be_forged_copied_returned_or_used_as_scalar() {
    let locals = vec![LocalType::Owner, LocalType::U64];
    let mut f = function(
        locals.clone(),
        vec![],
        vec![ret(vec![Op::Assign {
            dest: 0,
            value: Operand::U64(7),
        }])],
    );
    assert_eq!(check(&f), event(0, 0, Issue::WrongType));
    f.blocks[0].ops[0] = Op::Assign {
        dest: 1,
        value: Operand::Local(0),
    };
    assert_eq!(check(&f), event(0, 0, Issue::OwnerOperand));
    f.blocks[0].ops.clear();
    f.blocks[0].exit = Exit::Return(Some(Operand::Local(0)));
    assert_eq!(
        check(&f),
        Err(Diagnostic {
            location: Location::Terminator(0),
            issue: Issue::OwnerOperand
        })
    );
    f.params = vec![0];
    assert_eq!(
        check(&f),
        Err(Diagnostic {
            location: Location::Setup,
            issue: Issue::InvalidParameter
        })
    );
    f.params.clear();
    f.return_type = Some(LocalType::Owner);
    assert_eq!(
        check(&f),
        Err(Diagnostic {
            location: Location::Setup,
            issue: Issue::InvalidReturn
        })
    );
    f.return_type = None;
    f.locals.push(LocalType::Owner);
    assert_eq!(
        check(&f),
        Err(Diagnostic {
            location: Location::Setup,
            issue: Issue::OwnerCount
        })
    );
}

#[test]
fn lifecycle_errors_are_located_at_the_actual_operation() {
    let locals = vec![
        LocalType::Owner,
        LocalType::Bool,
        LocalType::U64,
        LocalType::U8,
    ];
    let mut f = function(locals, vec![], vec![ret(owner_ops())]);
    f.blocks[0].ops.remove(0);
    assert_eq!(
        check(&f),
        event(0, 0, Issue::Ownership(LoanIssue::ClosedStorage))
    );
    f.blocks[0].ops = vec![Op::Empty { owner: 0 }, Op::Empty { owner: 0 }];
    assert_eq!(
        check(&f),
        event(0, 1, owned(OwnershipError::NotDefinitelyEmpty))
    );
    f.blocks[0].ops = vec![
        Op::Empty { owner: 0 },
        Op::Drop { owner: 0 },
        Op::Drop { owner: 0 },
    ];
    assert_eq!(
        check(&f),
        event(0, 2, Issue::Ownership(LoanIssue::ClosedStorage))
    );
    f.blocks[0].ops[2] = Op::Len { owner: 0, dest: 2 };
    assert_eq!(
        check(&f),
        event(0, 2, Issue::Ownership(LoanIssue::ClosedStorage))
    );
    f.blocks[0].ops[2] = Op::Empty { owner: 0 };
    f.blocks[0].ops.push(Op::Drop { owner: 0 });
    check(&f).unwrap();
}

#[test]
fn exact_operand_types_and_slot_destinations_reject_even_dead_blocks() {
    let locals = vec![
        LocalType::Owner,
        LocalType::Bool,
        LocalType::U64,
        LocalType::U8,
    ];
    let mut f = function(locals, vec![], vec![ret(vec![]), ret(vec![])]);
    for op in [
        Op::ReserveTo {
            owner: 0,
            capacity: Operand::U8(4),
            success: 1,
        },
        Op::ReserveTo {
            owner: 0,
            capacity: Operand::U64(4),
            success: 2,
        },
        Op::Push {
            owner: 0,
            byte: Operand::U64(4),
            success: 1,
        },
        Op::Len { owner: 0, dest: 3 },
        Op::At {
            owner: 0,
            index: Operand::U64(0),
            dest: 2,
        },
        Op::At {
            owner: 0,
            index: Operand::Bool(false),
            dest: 3,
        },
        Op::Drop { owner: 2 },
    ] {
        f.blocks[1].ops = vec![op];
        assert_eq!(check(&f), event(1, 0, Issue::WrongType));
    }
    f.blocks[1].ops = vec![Op::Len { owner: 99, dest: 2 }];
    assert_eq!(check(&f), event(1, 0, Issue::InvalidLocal));
}

#[test]
fn both_status_branches_have_explicit_cleanup() {
    let mut f = function(
        vec![LocalType::Owner, LocalType::Bool],
        vec![],
        vec![
            branch(
                vec![
                    Op::Empty { owner: 0 },
                    Op::ReserveTo {
                        owner: 0,
                        capacity: Operand::U64(100),
                        success: 1,
                    },
                ],
                Operand::Local(1),
                1,
                2,
            ),
            ret(vec![Op::Drop { owner: 0 }]),
            ret(vec![Op::Drop { owner: 0 }]),
        ],
    );
    check(&f).unwrap();
    f.blocks[2].ops.clear();
    assert_eq!(
        check(&f),
        Err(Diagnostic {
            location: Location::Terminator(2),
            issue: owned(OwnershipError::OutstandingOwners)
        })
    );
}

#[test]
fn branch_join_never_hides_a_conditional_live_owner() {
    let mut f = function(
        vec![LocalType::Owner],
        vec![],
        vec![
            branch(vec![], Operand::Bool(true), 1, 2),
            go(vec![Op::Empty { owner: 0 }, Op::Drop { owner: 0 }], 3),
            go(vec![], 3),
            ret(vec![]),
        ],
    );
    check(&f).unwrap();
    f.blocks[1].ops.pop();
    assert_eq!(
        check(&f),
        Err(Diagnostic {
            location: Location::Edge { from: 2, to: 3 },
            issue: Issue::Ownership(LoanIssue::DifferentScopes)
        })
    );
}

#[test]
fn scalar_maybe_initialized_and_status_overwrite() {
    let mut f = function(
        vec![LocalType::Owner, LocalType::Bool, LocalType::U64],
        vec![2],
        vec![
            branch(vec![Op::Empty { owner: 0 }], Operand::Bool(true), 1, 2),
            go(
                vec![Op::ReserveTo {
                    owner: 0,
                    capacity: Operand::Local(2),
                    success: 1,
                }],
                3,
            ),
            go(vec![], 3),
            block(
                vec![Op::Drop { owner: 0 }],
                Exit::Return(Some(Operand::Local(1))),
            ),
        ],
    );
    f.return_type = Some(LocalType::Bool);
    assert_eq!(
        check(&f),
        Err(Diagnostic {
            location: Location::Terminator(3),
            issue: Issue::UninitializedScalar
        })
    );
    f.blocks[2].ops = vec![Op::Assign {
        dest: 1,
        value: Operand::Bool(false),
    }];
    check(&f).unwrap();
    f.params.clear();
    assert_eq!(check(&f), event(1, 0, Issue::UninitializedScalar));
}

#[test]
fn loop_fresh_owner_and_balanced_cleanup() {
    let mut f = function(
        vec![LocalType::Owner, LocalType::Bool],
        vec![1],
        vec![
            branch(vec![], Operand::Local(1), 1, 2),
            go(
                vec![
                    Op::Empty { owner: 0 },
                    Op::Push {
                        owner: 0,
                        byte: Operand::U8(1),
                        success: 1,
                    },
                    Op::Drop { owner: 0 },
                ],
                0,
            ),
            ret(vec![]),
        ],
    );
    check(&f).unwrap();
    f.blocks[1].ops.pop();
    assert_eq!(
        check(&f),
        Err(Diagnostic {
            location: Location::Edge { from: 1, to: 0 },
            issue: Issue::Ownership(LoanIssue::DifferentScopes)
        })
    );
}

#[test]
fn loop_exit_cannot_read_body_only_scalar() {
    let mut f = function(
        vec![LocalType::Owner, LocalType::U64],
        vec![],
        vec![
            go(vec![Op::Empty { owner: 0 }], 1),
            branch(vec![], Operand::Bool(false), 2, 3),
            go(vec![Op::Len { owner: 0, dest: 1 }], 1),
            block(
                vec![Op::Drop { owner: 0 }],
                Exit::Return(Some(Operand::Local(1))),
            ),
        ],
    );
    f.return_type = Some(LocalType::U64);
    assert_eq!(
        check(&f),
        Err(Diagnostic {
            location: Location::Terminator(3),
            issue: Issue::UninitializedScalar
        })
    );
    f.blocks[0].ops.insert(1, Op::Len { owner: 0, dest: 1 });
    check(&f).unwrap();
}

#[test]
fn malformed_cfg_and_parameter_ids_fail_closed() {
    let mut f = function(vec![LocalType::Bool], vec![0, 0], vec![ret(vec![])]);
    assert_eq!(
        check(&f),
        Err(Diagnostic {
            location: Location::Setup,
            issue: Issue::InvalidParameter
        })
    );
    f.params = vec![1];
    assert_eq!(
        check(&f),
        Err(Diagnostic {
            location: Location::Setup,
            issue: Issue::InvalidParameter
        })
    );
    f.params.clear();
    f.entry = 10;
    assert_eq!(
        check(&f),
        Err(Diagnostic {
            location: Location::Setup,
            issue: Issue::InvalidEntry
        })
    );
    f.entry = 0;
    f.blocks[0].exit = Exit::Goto(1);
    assert_eq!(
        check(&f),
        Err(Diagnostic {
            location: Location::Edge { from: 0, to: 1 },
            issue: Issue::InvalidSuccessor
        })
    );
}
