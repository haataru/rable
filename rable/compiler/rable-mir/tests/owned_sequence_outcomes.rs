use rable_mir::Ty;
use rable_mir::owned_sequence::*;

fn lit(shape: ShapeId, value: Value) -> Operand {
    Operand::Literal { shape, value }
}
fn local(kind: LocalKind, mutable: bool) -> LocalDecl {
    LocalDecl { kind, mutable }
}
fn pop() -> SequenceProgram {
    // Empty is dynamically known, but both typed outcomes must be valid.
    SequenceProgram {
        shapes: vec![Ty::U8, Ty::U64, Ty::Bool],
        locals: vec![
            local(LocalKind::Owner(OwnerType::vector(0)), true),
            local(LocalKind::Value(0), false),
        ],
        entry: 0,
        result: Some(0),
        blocks: vec![
            Block {
                ops: vec![Op::Empty { owner: 0 }],
                exit: Exit::TryPop {
                    owner: 0,
                    dest: 1,
                    some_block: 1,
                    none_block: 2,
                },
            },
            Block {
                ops: vec![Op::Drop { owner: 0 }],
                exit: Exit::Return(Some(Operand::Local(1))),
            },
            Block {
                ops: vec![Op::Drop { owner: 0 }],
                exit: Exit::Return(Some(lit(0, Value::U8(0)))),
            },
        ],
    }
}
fn replace(p: &mut SequenceProgram) {
    p.blocks[0].exit = Exit::TryReplace {
        owner: 0,
        index: lit(1, Value::U64(u64::MAX)),
        value: lit(0, Value::U8(9)),
        dest: 1,
        some_block: 1,
        none_block: 2,
    };
}
#[test]
fn conditional_payload_is_initialized_only_on_some_and_owner_remains_live() {
    let mut p = pop();
    assert!(check(&p).is_ok());
    replace(&mut p);
    assert!(check(&p).is_ok());
    p.blocks[2].exit = Exit::Return(Some(Operand::Local(1)));
    assert_eq!(
        check(&p).unwrap_err(),
        Diagnostic {
            block: Some(2),
            op: None,
            issue: Issue::UninitializedValue
        }
    );
    let mut p = pop();
    p.blocks[1].ops.clear();
    assert_eq!(check(&p).unwrap_err().issue, Issue::OutstandingOwner);
    p.blocks[0].ops.push(Op::Drop { owner: 0 });
    assert_eq!(check(&p).unwrap_err().issue, Issue::OwnerNotLive);
}
#[test]
fn joins_intersect_copy_initialization_not_owner_identity() {
    let mut p = pop();
    p.blocks[1].ops.clear();
    p.blocks[2].ops.clear();
    p.blocks[1].exit = Exit::Goto(3);
    p.blocks[2].exit = Exit::Goto(3);
    p.blocks.push(Block {
        ops: vec![Op::Drop { owner: 0 }],
        exit: Exit::Return(Some(Operand::Local(1))),
    });
    assert_eq!(check(&p).unwrap_err().issue, Issue::UninitializedValue);
    p.locals.push(local(LocalKind::Value(0), true));
    p.blocks[1].ops.push(Op::Copy {
        dest: 2,
        value: Operand::Local(1),
    });
    p.blocks[2].ops.push(Op::Copy {
        dest: 2,
        value: lit(0, Value::U8(0)),
    });
    p.blocks[3].exit = Exit::Return(Some(Operand::Local(2)));
    assert!(check(&p).is_ok());
    p.blocks[2].ops.push(Op::Drop { owner: 0 });
    assert_eq!(check(&p).unwrap_err().issue, Issue::OwnerJoin);
}
#[test]
fn exact_mode_shape_operands_and_unique_payload_producer() {
    let mut p = pop();
    p.locals[0].mutable = false;
    assert_eq!(check(&p).unwrap_err().issue, Issue::ImmutableOwner);
    let mut p = pop();
    p.locals[1].mutable = true;
    assert_eq!(check(&p).unwrap_err().issue, Issue::WrongType);
    let mut p = pop();
    p.locals[1].kind = LocalKind::Owner(OwnerType::vector(0));
    assert_eq!(check(&p).unwrap_err().issue, Issue::WrongType);
    let mut p = pop();
    p.locals[1].kind = LocalKind::Value(2);
    assert_eq!(check(&p).unwrap_err().issue, Issue::WrongType);
    let mut p = pop();
    replace(&mut p);
    let Exit::TryReplace { index, .. } = &mut p.blocks[0].exit else {
        panic!()
    };
    *index = lit(0, Value::U8(0));
    assert_eq!(check(&p).unwrap_err().issue, Issue::WrongType);
    replace(&mut p);
    let Exit::TryReplace { value, .. } = &mut p.blocks[0].exit else {
        panic!()
    };
    *value = lit(2, Value::Bool(true));
    assert_eq!(check(&p).unwrap_err().issue, Issue::WrongType);
    replace(&mut p);
    let Exit::TryReplace { value, .. } = &mut p.blocks[0].exit else {
        panic!()
    };
    *value = Operand::Local(1);
    assert_eq!(check(&p).unwrap_err().issue, Issue::UninitializedValue);
    let mut p = pop();
    p.blocks[0].ops.push(Op::Copy {
        dest: 1,
        value: lit(0, Value::U8(0)),
    });
    assert_eq!(check(&p).unwrap_err().issue, Issue::DuplicateInitialization);
}
#[test]
fn dead_conditional_exit_checked_and_cycle_rejected() {
    let mut p = pop();
    p.blocks.push(Block {
        ops: vec![],
        exit: Exit::TryPop {
            owner: 0,
            dest: 1,
            some_block: 1,
            none_block: 2,
        },
    });
    assert_eq!(
        check(&p).unwrap_err(),
        Diagnostic {
            block: Some(3),
            op: None,
            issue: Issue::DuplicateInitialization
        }
    );
    if let Exit::TryPop { dest, .. } = &mut p.blocks[3].exit {
        *dest = 0;
    }
    assert_eq!(check(&p).unwrap_err().issue, Issue::WrongType);
    p.locals.push(local(LocalKind::Value(0), false));
    p.blocks[3].exit = Exit::TryPop {
        owner: 0,
        dest: 2,
        some_block: 1,
        none_block: 3,
    };
    assert_eq!(check(&p).unwrap_err().issue, Issue::Cycle);
    p.blocks[3].exit = Exit::TryPop {
        owner: 0,
        dest: 2,
        some_block: 1,
        none_block: 1,
    };
    assert_eq!(check(&p).unwrap_err().issue, Issue::InvalidSuccessor);
}
