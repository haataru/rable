use rable_mir::Ty;
use rable_mir::owned_sequence::*;

fn inner(name: &str) -> Ty {
    Ty::Record {
        name: name.into(),
        fields: vec![("number".into(), Ty::I16)],
    }
}
fn record() -> Ty {
    Ty::Record {
        name: "Sample".into(),
        fields: vec![
            ("tick".into(), Ty::U64),
            ("nested".into(), inner("Inner")),
            ("empty".into(), Ty::Array(Box::new(Ty::U8), 0)),
        ],
    }
}
fn literal() -> Operand {
    Operand::Literal {
        shape: 0,
        value: Value::Record {
            name: "Sample".into(),
            fields: vec![
                Value::U64(7),
                Value::Record {
                    name: "Inner".into(),
                    fields: vec![Value::I16(-3)],
                },
                Value::Array(vec![]),
            ],
        },
    }
}
fn val(shape: ShapeId, mutable: bool) -> LocalDecl {
    LocalDecl {
        kind: LocalKind::Value(shape),
        mutable,
    }
}
fn base() -> SequenceProgram {
    SequenceProgram {
        shapes: vec![
            record(),
            Ty::U64,
            inner("Inner"),
            Ty::Array(Box::new(Ty::U8), 0),
            inner("Other"),
        ],
        locals: vec![
            val(0, false),
            val(1, true),
            val(2, false),
            val(3, false),
            val(4, false),
        ],
        entry: 0,
        blocks: vec![Block {
            ops: vec![
                Op::Copy {
                    dest: 0,
                    value: literal(),
                },
                Op::Project {
                    source: 0,
                    field: 0,
                    dest: 1,
                },
                Op::Project {
                    source: 0,
                    field: 1,
                    dest: 2,
                },
                Op::Project {
                    source: 0,
                    field: 2,
                    dest: 3,
                },
                Op::Project {
                    source: 0,
                    field: 0,
                    dest: 1,
                },
            ],
            exit: Exit::Return(Some(Operand::Local(1))),
        }],
        result: Some(1),
    }
}
fn issue(p: &SequenceProgram) -> Issue {
    check(p).unwrap_err().issue
}

#[test]
fn exact_scalar_nested_record_and_zero_width_field_shapes() {
    let p = base();
    assert_eq!(check(&p).unwrap().peak_owners, 0);
    assert_eq!(
        reject_projection(&p.blocks),
        Err(Diagnostic {
            block: Some(0),
            op: Some(1),
            issue: Issue::UnsupportedProjection,
        })
    );
}
#[test]
fn project_rejects_wrong_role_field_and_nominal_shape() {
    let mut p = base();
    p.blocks[0].ops[2] = Op::Project {
        source: 0,
        field: 1,
        dest: 4,
    };
    assert_eq!(issue(&p), Issue::WrongType);
    let mut p = base();
    p.blocks[0].ops[1] = Op::Project {
        source: 0,
        field: 99,
        dest: 1,
    };
    assert_eq!(issue(&p), Issue::InvalidField);
    let mut p = base();
    p.blocks[0].ops[2] = Op::Project {
        source: 1,
        field: 0,
        dest: 2,
    };
    assert_eq!(issue(&p), Issue::WrongType);
    let mut p = base();
    p.locals[0] = LocalDecl {
        kind: LocalKind::Owner(0),
        mutable: true,
    };
    p.blocks[0].ops[0] = Op::Empty { owner: 0 };
    assert_eq!(issue(&p), Issue::WrongType);
    let mut p = base();
    p.blocks[0].ops.remove(0);
    assert_eq!(issue(&p), Issue::UninitializedValue);
    let mut p = base();
    p.locals[1].mutable = false;
    assert_eq!(issue(&p), Issue::DuplicateInitialization);
}

#[test]
fn only_some_payload_may_be_projected_and_dead_metadata_checked() {
    let mut p = base();
    p.locals.push(LocalDecl {
        kind: LocalKind::Owner(0),
        mutable: true,
    });
    p.blocks = vec![
        Block {
            ops: vec![Op::Empty { owner: 5 }],
            exit: Exit::TryPop {
                owner: 5,
                dest: 0,
                some_block: 1,
                none_block: 2,
            },
        },
        Block {
            ops: vec![
                Op::Project {
                    source: 0,
                    field: 0,
                    dest: 1,
                },
                Op::Drop { owner: 5 },
            ],
            exit: Exit::Return(Some(Operand::Local(1))),
        },
        Block {
            ops: vec![Op::Drop { owner: 5 }],
            exit: Exit::Return(Some(Operand::Literal {
                shape: 1,
                value: Value::U64(0),
            })),
        },
    ];
    assert!(check(&p).is_ok());
    p.blocks[2].ops.insert(
        0,
        Op::Project {
            source: 0,
            field: 0,
            dest: 1,
        },
    );
    assert_eq!(issue(&p), Issue::UninitializedValue);
    p.blocks[2].ops.remove(0);
    p.blocks.push(Block {
        ops: vec![Op::Project {
            source: 0,
            field: 1,
            dest: 4,
        }],
        exit: Exit::Return(Some(Operand::Literal {
            shape: 1,
            value: Value::U64(0),
        })),
    });
    let d = check(&p).unwrap_err();
    assert_eq!(
        (d.block, d.op, d.issue),
        (Some(3), Some(0), Issue::WrongType)
    );
}

#[test]
fn module_project_is_effect_free_but_staged_consumers_refuse() {
    let mut root = base();
    root.locals.push(LocalDecl {
        kind: LocalKind::Owner(0),
        mutable: true,
    });
    let functions = vec![
        SequenceFunction {
            name: "main".into(),
            params: vec![],
            locals: root.locals,
            entry: 0,
            blocks: vec![Block {
                ops: vec![
                    Op::Empty { owner: 5 },
                    Op::Copy {
                        dest: 0,
                        value: literal(),
                    },
                    Op::Call {
                        callee: 1,
                        args: vec![CallArg::Copy(Operand::Local(0))],
                        dest: CallDest::Copy(1),
                    },
                    Op::Drop { owner: 5 },
                ],
                exit: Exit::Return(Some(Operand::Local(1))),
            }],
            result: FunctionResult::Copy(1),
            effects: vec![Effect::Alloc],
            returns: ReturnRelation::Copy(vec![ReturnAlternative::Literal(Value::U64(7))]),
        },
        SequenceFunction {
            name: "tick".into(),
            params: vec![0],
            locals: vec![val(0, false), val(1, false)],
            entry: 0,
            blocks: vec![Block {
                ops: vec![Op::Project {
                    source: 0,
                    field: 0,
                    dest: 1,
                }],
                exit: Exit::Return(Some(Operand::Local(1))),
            }],
            result: FunctionResult::Copy(1),
            effects: vec![],
            returns: ReturnRelation::Copy(vec![ReturnAlternative::Literal(Value::U64(7))]),
        },
    ];
    let module = SequenceModule {
        shapes: root.shapes,
        functions,
        entry: 0,
    };
    assert_eq!(check_module(&module).unwrap().peak_owners, 1);
    assert_eq!(
        reject_module_projection(&module),
        Err(ModuleDiagnostic {
            function: Some(1),
            block: Some(0),
            op: Some(0),
            issue: Issue::UnsupportedProjection
        })
    );
}
