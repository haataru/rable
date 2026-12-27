use rable_logic::{
    OwnedSequenceProofError, SequenceGrowthOutcome, SequenceModuleArgument, SequenceModuleEvent,
    SequenceModuleProofError, SequenceModuleResult, verify_owned_sequence, verify_sequence_module,
};
use rable_mir::Ty;
use rable_mir::owned_sequence::{
    Block, CallArg, CallDest, Effect, Exit, FunctionResult, LocalDecl, LocalKind, Op, Operand,
    ReturnAlternative, ReturnRelation, SequenceFunction, SequenceModule, SequenceProgram, Value,
};

const OUTER: usize = 0;
const INNER: usize = 1;
const U64: usize = 2;
const I16: usize = 3;
const EMPTY: usize = 4;
const FLAGS: usize = 5;
const BOOL: usize = 6;
const OTHER: usize = 7;
const OTHER_EMPTY: usize = 8;

fn inner(name: &str) -> Ty {
    Ty::Record {
        name: name.into(),
        fields: vec![
            ("reading".into(), Ty::I16),
            ("flags".into(), Ty::Array(Box::new(Ty::Bool), 2)),
        ],
    }
}
fn shapes() -> Vec<Ty> {
    vec![
        Ty::Record {
            name: "Outer".into(),
            fields: vec![
                ("tick".into(), Ty::U64),
                ("nested".into(), inner("Inner")),
                ("empty".into(), Ty::Array(Box::new(Ty::U8), 0)),
            ],
        },
        inner("Inner"),
        Ty::U64,
        Ty::I16,
        Ty::Array(Box::new(Ty::U8), 0),
        Ty::Array(Box::new(Ty::Bool), 2),
        Ty::Bool,
        inner("Other"),
        Ty::Array(Box::new(Ty::Bool), 0),
    ]
}
fn inner_value() -> Value {
    Value::Record {
        name: "Inner".into(),
        fields: vec![
            Value::I16(i16::MIN),
            Value::Array(vec![Value::Bool(true), Value::Bool(false)]),
        ],
    }
}
fn outer_value() -> Value {
    Value::Record {
        name: "Outer".into(),
        fields: vec![Value::U64(u64::MAX), inner_value(), Value::Array(vec![])],
    }
}
fn lit(shape: usize, value: Value) -> Operand {
    Operand::Literal { shape, value }
}
fn local(id: usize) -> Operand {
    Operand::Local(id)
}
fn value(shape: usize, mutable: bool) -> LocalDecl {
    LocalDecl {
        kind: LocalKind::Value(shape),
        mutable,
    }
}
fn owner(shape: usize, mutable: bool) -> LocalDecl {
    LocalDecl {
        kind: LocalKind::Owner(rable_mir::owned_sequence::OwnerType::vector(shape)),
        mutable,
    }
}
fn block(ops: Vec<Op>, exit: Exit) -> Block {
    Block { ops, exit }
}
fn project(source: usize, field: usize, dest: usize) -> Op {
    Op::Project {
        source,
        field,
        dest,
    }
}

fn pure(result: usize, ret: usize) -> SequenceProgram {
    SequenceProgram {
        shapes: shapes(),
        locals: vec![
            value(OUTER, false),
            value(INNER, false),
            value(I16, false),
            value(FLAGS, false),
            value(EMPTY, false),
            value(U64, true),
            value(OTHER, false),
            value(OTHER_EMPTY, false),
        ],
        entry: 0,
        blocks: vec![block(
            vec![
                Op::Copy {
                    dest: 0,
                    value: lit(OUTER, outer_value()),
                },
                project(0, 1, 1),
                project(1, 0, 2),
                project(1, 1, 3),
                project(0, 2, 4),
                project(0, 0, 5),
                Op::Copy {
                    dest: 5,
                    value: lit(U64, Value::U64(0)),
                },
                // A projection overwrites its mutable copy destination,
                // not the source; repeating the read yields the original.
                project(0, 0, 5),
            ],
            Exit::Return(Some(local(ret))),
        )],
        result: Some(result),
    }
}

#[test]
fn exact_nested_scalar_array_and_zero_width_field_copy() {
    for (shape, ret, expected) in [
        (OUTER, 0, outer_value()),
        (INNER, 1, inner_value()),
        (I16, 2, Value::I16(i16::MIN)),
        (
            FLAGS,
            3,
            Value::Array(vec![Value::Bool(true), Value::Bool(false)]),
        ),
        (EMPTY, 4, Value::Array(vec![])),
        (U64, 5, Value::U64(u64::MAX)),
    ] {
        let p = pure(shape, ret);
        let proof = verify_owned_sequence(&p, &[Some(expected.clone())]).unwrap();
        assert_eq!(proof.program(), &p);
        assert_eq!(proof.normal_paths(), 1);
        assert_eq!(proof.observed_returns(), &[Some(expected)]);
        assert!(proof.observations()[0].growth.is_empty());
    }
    assert!(matches!(
        verify_owned_sequence(&pure(I16, 2), &[Some(Value::I16(0))]),
        Err(OwnedSequenceProofError::UnexpectedReturn {
            actual: Some(Value::I16(i16::MIN)),
            ..
        })
    ));
}

#[test]
fn same_layout_does_not_authorize_wrong_nominal_or_empty_array_shape() {
    let mut p = pure(U64, 5);
    p.blocks[0].ops[1] = project(0, 1, 6);
    assert!(matches!(
        verify_owned_sequence(&p, &[Some(Value::U64(u64::MAX))]),
        Err(OwnedSequenceProofError::Structural(_))
    ));
    let mut p = pure(U64, 5);
    p.blocks[0].ops[4] = project(0, 2, 7);
    assert!(matches!(
        verify_owned_sequence(&p, &[Some(Value::U64(u64::MAX))]),
        Err(OwnedSequenceProofError::Structural(_))
    ));
    let mut p = pure(U64, 5);
    p.blocks.push(block(
        vec![project(0, 99, 5)],
        Exit::Return(Some(lit(U64, Value::U64(0)))),
    ));
    assert!(matches!(
        verify_owned_sequence(&p, &[Some(Value::U64(u64::MAX))]),
        Err(OwnedSequenceProofError::Structural(_))
    ));
    let mut p = pure(U64, 5);
    p.blocks[0].ops.remove(0);
    assert!(matches!(
        verify_owned_sequence(&p, &[Some(Value::U64(u64::MAX))]),
        Err(OwnedSequenceProofError::Structural(_))
    ));
}

fn module() -> SequenceModule {
    SequenceModule {
        shapes: shapes(),
        entry: 0,
        functions: vec![
            SequenceFunction {
                name: "main".into(),
                params: vec![],
                entry: 0,
                locals: vec![
                    owner(OUTER, true),
                    value(BOOL, true),
                    owner(BOOL, false),
                    value(I16, false),
                ],
                blocks: vec![
                    block(
                        vec![
                            Op::Empty { owner: 0 },
                            Op::Empty { owner: 2 },
                            Op::ReserveTo {
                                owner: 0,
                                target: lit(U64, Value::U64(1)),
                                success: 1,
                            },
                        ],
                        Exit::Branch {
                            condition: local(1),
                            then_block: 1,
                            else_block: 2,
                        },
                    ),
                    block(
                        vec![Op::Push {
                            owner: 0,
                            value: lit(OUTER, outer_value()),
                            success: 1,
                        }],
                        Exit::Goto(2),
                    ),
                    block(
                        vec![
                            Op::Call {
                                callee: 1,
                                args: vec![CallArg::Take(0)],
                                dest: CallDest::Copy(3),
                            },
                            Op::Drop { owner: 2 },
                        ],
                        Exit::Return(Some(local(3))),
                    ),
                ],
                result: FunctionResult::Copy(I16),
                effects: vec![Effect::Alloc],
                returns: ReturnRelation::Copy(vec![
                    ReturnAlternative::Literal(Value::I16(i16::MIN)),
                    ReturnAlternative::Literal(Value::I16(0)),
                ]),
            },
            SequenceFunction {
                name: "extract".into(),
                params: vec![0],
                entry: 0,
                locals: vec![
                    owner(OUTER, false),
                    owner(OUTER, true),
                    value(OUTER, false),
                    value(INNER, false),
                    value(I16, false),
                ],
                blocks: vec![
                    block(
                        vec![Op::Move { source: 0, dest: 1 }],
                        Exit::TryPop {
                            owner: 1,
                            dest: 2,
                            some_block: 1,
                            none_block: 2,
                        },
                    ),
                    block(
                        vec![project(2, 1, 3), project(3, 0, 4), Op::Drop { owner: 1 }],
                        Exit::Return(Some(local(4))),
                    ),
                    block(
                        vec![Op::Drop { owner: 1 }],
                        Exit::Return(Some(lit(I16, Value::I16(0)))),
                    ),
                ],
                result: FunctionResult::Copy(I16),
                effects: vec![Effect::Alloc],
                returns: ReturnRelation::Copy(vec![
                    ReturnAlternative::Literal(Value::I16(i16::MIN)),
                    ReturnAlternative::Literal(Value::I16(0)),
                ]),
            },
        ],
    }
}

#[test]
fn complete_owner_module_paths_project_only_some_initialized_payload() {
    let m = module();
    let proof = verify_sequence_module(&m).unwrap();
    assert_eq!(proof.normal_paths(), 2);
    assert_eq!(proof.bounds().peak_owners, 2);
    for row in proof.observations() {
        assert!(!row.events.iter().any(|e| matches!(
            e,
            SequenceModuleEvent::LoanStart { .. }
                | SequenceModuleEvent::LoanEnd { .. }
                | SequenceModuleEvent::TextConversion { .. }
        )));
        let available = matches!(
            row.events[0],
            SequenceModuleEvent::Growth {
                outcome: SequenceGrowthOutcome::Available,
                ..
            }
        );
        let expected = Value::I16(if available { i16::MIN } else { 0 });
        assert_eq!(row.return_value, Some(expected.clone()));
        assert!(
            matches!(&row.events[1],SequenceModuleEvent::OwnerCall{arguments,..}
            if matches!(&arguments[..],[SequenceModuleArgument::Take(s)] if s.identity==0 && s.prefix.len()==usize::from(available)))
        );
        assert!(
            matches!(&row.events[2],SequenceModuleEvent::Return{return_value:SequenceModuleResult::Copy{shape:I16,value},..}
            if value==&expected)
        );
    }
    let mut wrong = m.clone();
    wrong.functions[1].returns =
        ReturnRelation::Copy(vec![ReturnAlternative::Literal(Value::I16(0))]);
    assert!(matches!(
        verify_sequence_module(&wrong),
        Err(SequenceModuleProofError::UnexpectedOwnerReturn{actual,..})
            if matches!(actual.as_ref(),SequenceModuleResult::Copy{shape:I16,value:Value::I16(i16::MIN)})
    ));
    let mut uninitialized = m;
    uninitialized.functions[1].blocks[2]
        .ops
        .insert(0, project(2, 1, 3));
    assert!(matches!(
        verify_sequence_module(&uninitialized),
        Err(SequenceModuleProofError::Structural(_))
    ));
}
