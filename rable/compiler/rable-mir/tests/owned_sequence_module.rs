use rable_mir::Ty;
use rable_mir::owned_sequence::*;

fn val(shape: ShapeId, mutable: bool) -> LocalDecl {
    LocalDecl {
        kind: LocalKind::Value(shape),
        mutable,
    }
}
fn owner(shape: ShapeId) -> LocalDecl {
    LocalDecl {
        kind: LocalKind::Owner(OwnerType::vector(shape)),
        mutable: true,
    }
}
fn byte(x: u8) -> Operand {
    Operand::Literal {
        shape: 0,
        value: Value::U8(x),
    }
}
fn block(ops: Vec<Op>, exit: Exit) -> Block {
    Block { ops, exit }
}
fn base() -> SequenceModule {
    SequenceModule {
        shapes: vec![Ty::U8, Ty::Bool, Ty::U64],
        entry: 0,
        functions: vec![
            SequenceFunction {
                name: "main".into(),
                params: vec![],
                locals: vec![owner(0), val(0, true)],
                entry: 0,
                blocks: vec![block(
                    vec![
                        Op::Empty { owner: 0 },
                        Op::Copy {
                            dest: 1,
                            value: byte(7),
                        },
                        Op::Call {
                            callee: 1,
                            args: vec![CallArg::Copy(Operand::Local(1))],
                            dest: CallDest::Copy(1),
                        },
                        Op::Drop { owner: 0 },
                    ],
                    Exit::Return(Some(Operand::Local(1))),
                )],
                result: FunctionResult::Copy(0),
                effects: vec![Effect::Alloc],
                returns: ReturnRelation::Copy(vec![ReturnAlternative::Literal(Value::U8(7))]),
            },
            SequenceFunction {
                name: "save".into(),
                params: vec![0],
                locals: vec![val(0, false), owner(0)],
                entry: 0,
                blocks: vec![block(
                    vec![Op::Empty { owner: 1 }, Op::Drop { owner: 1 }],
                    Exit::Return(Some(Operand::Local(0))),
                )],
                result: FunctionResult::Copy(0),
                effects: vec![Effect::Alloc],
                returns: ReturnRelation::Copy(vec![ReturnAlternative::Param(0)]),
            },
        ],
    }
}
fn issue(p: &SequenceModule) -> Issue {
    check_module(p).expect_err("rejected graph").issue
}

#[test]
fn initialized_copy_actual_and_transitive_suspended_frame_bounds() {
    let mut p = base();
    let checked = check_module(&p).unwrap();
    assert_eq!(checked.functions[1].peak_owners, 1);
    assert_eq!(checked.functions[0].peak_owners, 2);
    assert_eq!(
        (
            checked.peak_owners,
            checked.peak_cells,
            checked.peak_locals,
            checked.call_depth
        ),
        (2, 128, 4, 2)
    );

    p.functions.push(SequenceFunction {
        name: "unit".into(),
        params: vec![0],
        locals: vec![val(0, false)],
        entry: 0,
        blocks: vec![block(vec![], Exit::Return(None))],
        result: FunctionResult::Unit,
        effects: vec![],
        returns: ReturnRelation::Unit,
    });
    p.functions[1].blocks[0].ops.insert(
        1,
        Op::Call {
            callee: 2,
            args: vec![CallArg::Copy(Operand::Local(0))],
            dest: CallDest::Unit,
        },
    );
    let checked = check_module(&p).unwrap();
    assert_eq!(
        (
            checked.peak_owners,
            checked.peak_cells,
            checked.peak_locals,
            checked.call_depth
        ),
        (2, 128, 5, 3)
    );
}

#[test]
fn wrong_call_operands_destinations_and_parameter_defs_rejected() {
    let mut p = base();
    p.functions[0].blocks[0].ops.remove(1);
    let diagnostic = check_module(&p).unwrap_err();
    assert_eq!(
        diagnostic,
        ModuleDiagnostic {
            function: Some(0),
            block: Some(0),
            op: Some(1),
            issue: Issue::UninitializedValue,
        }
    );
    let mut p = base();
    p.functions[0].blocks[0].ops[2] = Op::Call {
        callee: 1,
        args: vec![CallArg::Copy(Operand::Local(0))],
        dest: CallDest::Copy(1),
    };
    assert_eq!(issue(&p), Issue::WrongType);
    let mut p = base();
    p.functions[0].blocks[0].ops[2] = Op::Call {
        callee: 1,
        args: vec![],
        dest: CallDest::Copy(1),
    };
    assert_eq!(issue(&p), Issue::InvalidParameter);
    let mut p = base();
    p.functions[0].blocks[0].ops[2] = Op::Call {
        callee: 1,
        args: vec![CallArg::Copy(byte(7))],
        dest: CallDest::Unit,
    };
    assert_eq!(issue(&p), Issue::InvalidReturn);
    let mut p = base();
    p.functions[1].params.push(0);
    assert_eq!(issue(&p), Issue::InvalidParameter);
    let mut p = base();
    p.functions[1].locals[0].mutable = true;
    assert_eq!(issue(&p), Issue::InvalidParameter);
    let mut p = base();
    p.functions[1].blocks[0].ops.push(Op::Copy {
        dest: 0,
        value: byte(9),
    });
    assert_eq!(issue(&p), Issue::DuplicateInitialization);
}

#[test]
fn every_frame_cleanup_and_shared_owner_peak() {
    let mut p = base();
    p.functions[1].blocks[0].ops.pop();
    let d = check_module(&p).unwrap_err();
    assert_eq!((d.function, d.issue), (Some(1), Issue::OutstandingOwner));

    let mut p = base();
    // Exactly four combined live owners is OK; five is not.
    for id in 2..4 {
        p.functions[1].locals.push(owner(0));
        p.functions[1].blocks[0]
            .ops
            .insert(0, Op::Empty { owner: id });
        p.functions[1].blocks[0].ops.push(Op::Drop { owner: id });
    }
    assert_eq!(check_module(&p).unwrap().peak_owners, 4);
    p.functions[1].locals.push(owner(0));
    p.functions[1].blocks[0]
        .ops
        .insert(0, Op::Empty { owner: 4 });
    p.functions[1].blocks[0].ops.push(Op::Drop { owner: 4 });
    let d = check_module(&p).unwrap_err();
    assert_eq!(
        (d.function, d.block, d.op, d.issue),
        (Some(0), Some(0), Some(2), Issue::ResourcePeak)
    );
}

#[test]
fn relations_and_effects_are_exact_and_dead_calls_are_checked() {
    let mut p = base();
    p.functions[1].returns = ReturnRelation::Copy(vec![ReturnAlternative::Param(1)]);
    assert_eq!(issue(&p), Issue::InvalidRelation);
    let mut p = base();
    p.functions[1].returns = ReturnRelation::Copy(vec![ReturnAlternative::Literal(Value::U64(7))]);
    assert_eq!(issue(&p), Issue::InvalidValue);
    let mut p = base();
    p.functions[1].effects.clear();
    assert_eq!(issue(&p), Issue::InvalidEffect);
    let mut p = base();
    p.functions[1].blocks.push(block(
        vec![Op::Call {
            callee: 99,
            args: vec![],
            dest: CallDest::Unit,
        }],
        Exit::Return(Some(byte(7))),
    ));
    let d = check_module(&p).unwrap_err();
    assert_eq!(
        (d.function, d.block, d.issue),
        (Some(1), Some(1), Issue::InvalidFunction)
    );
    let mut p = base();
    p.functions[1].locals.push(val(0, true));
    p.functions[1].blocks.push(block(
        vec![Op::Call {
            callee: 1,
            args: vec![CallArg::Copy(byte(7))],
            dest: CallDest::Copy(2),
        }],
        Exit::Return(Some(byte(7))),
    ));
    assert_eq!(issue(&p), Issue::CallCycle);
}

#[test]
fn depth_budget_and_legacy_fail_closed() {
    let mut p = base();
    for i in 2..=MAX_CALL_DEPTH {
        p.functions[i - 1].locals.push(val(0, true));
        p.functions[i - 1].blocks[0].ops.push(Op::Call {
            callee: i,
            args: vec![CallArg::Copy(byte(7))],
            dest: CallDest::Copy(2),
        });
        p.functions.push(SequenceFunction {
            name: format!("helper_{i}"),
            params: vec![0],
            locals: vec![val(0, false), owner(0)],
            entry: 0,
            blocks: vec![block(
                vec![Op::Empty { owner: 1 }, Op::Drop { owner: 1 }],
                Exit::Return(Some(Operand::Local(0))),
            )],
            result: FunctionResult::Copy(0),
            effects: vec![Effect::Alloc],
            returns: ReturnRelation::Copy(vec![ReturnAlternative::Param(0)]),
        });
    }
    assert_eq!(issue(&p), Issue::CallDepth);
    let p = base();
    let f = &p.functions[0];
    let single = SequenceProgram {
        shapes: p.shapes.clone(),
        locals: f.locals.clone(),
        entry: f.entry,
        blocks: f.blocks.clone(),
        result: f.result.copy_result().unwrap(),
    };
    assert_eq!(check(&single).unwrap_err().issue, Issue::UnsupportedCall);
}
