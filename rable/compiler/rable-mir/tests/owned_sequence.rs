use rable_mir::Ty;
use rable_mir::owned_sequence::*;

fn sample() -> Ty {
    Ty::Record {
        name: "Sample".into(),
        fields: vec![("tick".into(), Ty::U64), ("reading".into(), Ty::I32)],
    }
}
fn record_value(tick: u64, reading: i32) -> Value {
    Value::Record {
        name: "Sample".into(),
        fields: vec![Value::U64(tick), Value::I32(reading)],
    }
}
fn local(kind: LocalKind, mutable: bool) -> LocalDecl {
    LocalDecl { kind, mutable }
}
fn literal(shape: ShapeId, value: Value) -> Operand {
    Operand::Literal { shape, value }
}
fn block(ops: Vec<Op>, exit: Exit) -> Block {
    Block { ops, exit }
}
fn example() -> SequenceProgram {
    SequenceProgram {
        shapes: vec![Ty::U64, Ty::Bool, sample(), Ty::Array(Box::new(Ty::U8), 0)],
        locals: vec![
            local(LocalKind::Owner(OwnerType::vector(2)), true),
            local(LocalKind::Value(2), false),
            local(LocalKind::Value(1), true),
            local(LocalKind::Value(2), false),
            local(LocalKind::Value(0), false),
            local(LocalKind::Owner(OwnerType::vector(2)), false),
        ],
        entry: 0,
        result: Some(2),
        blocks: vec![
            block(
                vec![
                    Op::Empty { owner: 0 },
                    Op::Copy {
                        dest: 1,
                        value: literal(2, record_value(9, -7)),
                    },
                    Op::ReserveTo {
                        owner: 0,
                        target: literal(0, Value::U64(1)),
                        success: 2,
                    },
                ],
                Exit::Branch {
                    condition: Operand::Local(2),
                    then_block: 1,
                    else_block: 2,
                },
            ),
            block(
                vec![
                    Op::Push {
                        owner: 0,
                        value: Operand::Local(1),
                        success: 2,
                    },
                    Op::At {
                        owner: 0,
                        index: literal(0, Value::U64(0)),
                        dest: 3,
                    },
                    Op::Len { owner: 0, dest: 4 },
                    Op::Move { source: 0, dest: 5 },
                    Op::Drop { owner: 5 },
                ],
                Exit::Return(Some(Operand::Local(3))),
            ),
            block(
                vec![Op::Drop { owner: 0 }],
                Exit::Return(Some(literal(2, record_value(0, 0)))),
            ),
        ],
    }
}
#[test]
fn exact_closed_shape_and_width_capacity_budget() {
    for ty in [
        Ty::I8,
        Ty::I16,
        Ty::I32,
        Ty::I64,
        Ty::U8,
        Ty::U16,
        Ty::U32,
        Ty::U64,
        Ty::Bool,
    ] {
        assert_eq!(
            shape(&ty).unwrap(),
            ElementShape {
                leaves: 1,
                cost: 1,
                cap: 64
            }
        );
    }
    assert_eq!(
        shape(&sample()).unwrap(),
        ElementShape {
            leaves: 2,
            cost: 2,
            cap: 32
        }
    );
    assert_eq!(
        shape(&Ty::Array(Box::new(sample()), 3)).unwrap(),
        ElementShape {
            leaves: 6,
            cost: 6,
            cap: 10
        }
    );
    assert_eq!(
        shape(&Ty::Array(Box::new(Ty::Bool), 32)).unwrap(),
        ElementShape {
            leaves: 32,
            cost: 32,
            cap: 2
        }
    );
    for ty in [
        Ty::Array(Box::new(Ty::U8), 0),
        Ty::Array(Box::new(sample()), 0),
    ] {
        assert_eq!(
            shape(&ty).unwrap(),
            ElementShape {
                leaves: 0,
                cost: 1,
                cap: 64
            }
        );
        validate_value(&ty, &Value::Array(vec![])).unwrap();
    }
    for ty in [
        Ty::Unit,
        Ty::Slice(Box::new(Ty::U8)),
        Ty::Ref {
            mutable: false,
            inner: Box::new(Ty::U8),
        },
        Ty::Array(Box::new(Ty::U8), 33),
        Ty::Array(Box::new(Ty::Array(Box::new(Ty::U8), 1)), 0),
        Ty::Array(
            Box::new(Ty::Ref {
                mutable: false,
                inner: Box::new(Ty::U8),
            }),
            0,
        ),
        Ty::Record {
            name: "Bad".into(),
            fields: vec![("x".into(), Ty::Unit)],
        },
        Ty::Array(
            Box::new(Ty::Record {
                name: "Bad".into(),
                fields: vec![],
            }),
            0,
        ),
        Ty::Enum {
            name: "E".into(),
            variants: vec!["A".into()],
        },
    ] {
        assert!(shape(&ty).is_err(), "{ty:?}");
    }
}
#[test]
fn full_initialized_value_nominal_shape_and_array_extent() {
    validate_value(&sample(), &record_value(9, -7)).unwrap();
    let ty = Ty::Array(Box::new(sample()), 2);
    validate_value(
        &ty,
        &Value::Array(vec![
            record_value(0, i32::MIN),
            record_value(u64::MAX, i32::MAX),
        ]),
    )
    .unwrap();
    for invalid in [
        Value::Record {
            name: "Other".into(),
            fields: vec![Value::U64(9), Value::I32(-7)],
        },
        Value::Record {
            name: "Sample".into(),
            fields: vec![Value::U64(9)],
        },
        Value::Record {
            name: "Sample".into(),
            fields: vec![Value::U64(9), Value::I64(-7)],
        },
        Value::Record {
            name: "Sample".into(),
            fields: vec![Value::I32(-7), Value::U64(9)],
        },
        Value::Record {
            name: "Sample".into(),
            fields: vec![Value::U64(9), Value::I32(-7), Value::Bool(true)],
        },
    ] {
        assert_eq!(
            validate_value(&sample(), &invalid),
            Err(Issue::InvalidValue)
        );
    }
    assert_eq!(
        validate_value(&ty, &Value::Array(vec![record_value(0, 0)])),
        Err(Issue::InvalidValue)
    );
    assert_eq!(
        validate_value(&Ty::U8, &Value::U16(7)),
        Err(Issue::InvalidValue)
    );
}
#[test]
fn graph_tracks_typed_copy_roles_and_linear_cleanup_not_dynamic_proof() {
    let p = example();
    let c = check(&p).unwrap();
    assert_eq!(c.peak_owners, 1);
    assert_eq!(c.peak_cells, 64);
    assert_eq!(c.work, 12);
    let mut p = p;
    let Op::ReserveTo { target, .. } = &mut p.blocks[0].ops[2] else {
        panic!()
    };
    *target = literal(0, Value::U64(65));
    // Bounds/proof profile non-admission is independent of structural type
    // checking; a large request is not an implicit false status.
    assert!(check(&p).is_ok());
    let Op::At { index, .. } = &mut p.blocks[1].ops[1] else {
        panic!()
    };
    *index = literal(0, Value::U64(u64::MAX));
    assert!(check(&p).is_ok());
}
#[test]
fn nominal_table_and_wrong_copy_owner_roles_reject_even_dead() {
    let mut p = example();
    p.shapes.push(sample());
    assert_eq!(check(&p).unwrap_err().issue, Issue::DuplicateShape);
    let mut p = example();
    p.shapes.push(Ty::Record {
        name: "Sample".into(),
        fields: vec![("tick".into(), Ty::U32), ("reading".into(), Ty::I32)],
    });
    assert_eq!(check(&p).unwrap_err().issue, Issue::NominalMismatch);
    let mut p = example();
    p.shapes.push(Ty::Record {
        name: "Other".into(),
        fields: vec![("tick".into(), Ty::U64), ("reading".into(), Ty::I32)],
    });
    p.locals[5].kind = LocalKind::Owner(OwnerType::vector(4));
    assert_eq!(check(&p).unwrap_err().issue, Issue::WrongType);
    let mut p = example();
    p.blocks[0].ops[1] = Op::Copy {
        dest: 1,
        value: Operand::Local(0),
    };
    assert_eq!(check(&p).unwrap_err().issue, Issue::WrongType);
    let mut p = example();
    p.blocks.push(block(
        vec![Op::Empty { owner: 1 }],
        Exit::Return(Some(literal(2, record_value(0, 0)))),
    ));
    assert_eq!(
        check(&p).unwrap_err(),
        Diagnostic {
            block: Some(3),
            op: Some(0),
            issue: Issue::WrongType
        }
    );
    p.blocks[3].ops[0] = Op::Empty { owner: 0 };
    assert_eq!(check(&p).unwrap_err().issue, Issue::DuplicateInitialization);
}
#[test]
fn exact_owner_origins_and_definite_values_across_both_edges() {
    let mut p = example();
    p.blocks[1].ops.pop();
    assert_eq!(check(&p).unwrap_err().issue, Issue::OutstandingOwner);
    let mut p = example();
    p.blocks[1].ops.push(Op::Drop { owner: 0 });
    assert_eq!(check(&p).unwrap_err().issue, Issue::OwnerNotLive);
    let mut p = example();
    p.locals[0].mutable = false;
    assert_eq!(check(&p).unwrap_err().issue, Issue::ImmutableOwner);
    let mut p = example();
    p.blocks[1].ops.truncate(3);
    p.blocks[1].exit = Exit::Goto(3);
    p.blocks[2].ops.clear();
    p.blocks[2].exit = Exit::Goto(3);
    p.blocks.push(block(
        vec![Op::Drop { owner: 0 }],
        Exit::Return(Some(Operand::Local(3))),
    ));
    assert_eq!(check(&p).unwrap_err().issue, Issue::UninitializedValue);
    p.blocks[2].ops.push(Op::Drop { owner: 0 });
    assert_eq!(check(&p).unwrap_err().issue, Issue::OwnerJoin);
    p.blocks[2].exit = Exit::Goto(2);
    assert_eq!(check(&p).unwrap_err().issue, Issue::Cycle);
}
#[test]
fn mixed_shape_peak_uses_logical_element_cost_and_no_extra_owner() {
    let mut p = SequenceProgram {
        shapes: vec![
            Ty::U8,
            Ty::Array(Box::new(Ty::U8), 3),
            sample(),
            Ty::Array(Box::new(Ty::Bool), 0),
        ],
        locals: (0..4)
            .map(|id| local(LocalKind::Owner(OwnerType::vector(id)), false))
            .collect(),
        entry: 0,
        result: None,
        blocks: vec![block(
            (0..4)
                .map(|owner| Op::Empty { owner })
                .chain((0..4).map(|owner| Op::Drop { owner }))
                .collect(),
            Exit::Return(None),
        )],
    };
    let c = check(&p).unwrap();
    assert_eq!((c.peak_owners, c.peak_cells), (4, 255));
    p.locals
        .push(local(LocalKind::Owner(OwnerType::vector(0)), false));
    p.blocks[0].ops.insert(4, Op::Empty { owner: 4 });
    p.blocks[0].ops.push(Op::Drop { owner: 4 });
    assert_eq!(check(&p).unwrap_err().issue, Issue::ResourcePeak);
}
