use rable_logic::{
    SequenceGrowthOutcome, SequenceModuleEvent, SequenceModuleProofError, verify_sequence_module,
};
use rable_mir::Ty;
use rable_mir::owned_sequence::{
    self as ir, Block, Effect, Exit, LocalDecl, LocalKind, Op, Operand, ReturnAlternative,
    SequenceFunction, SequenceModule, Value,
};

fn decl(kind: LocalKind, mutable: bool) -> LocalDecl {
    LocalDecl { kind, mutable }
}
fn owner(shape: usize) -> LocalDecl {
    decl(LocalKind::Owner(shape), true)
}
fn copy(shape: usize, mutable: bool) -> LocalDecl {
    decl(LocalKind::Value(shape), mutable)
}
fn lit(shape: usize, value: Value) -> Operand {
    Operand::Literal { shape, value }
}
fn local(id: usize) -> Operand {
    Operand::Local(id)
}
fn number(value: u64) -> Operand {
    lit(1, Value::U64(value))
}
fn block(ops: Vec<Op>, exit: Exit) -> Block {
    Block { ops, exit }
}
fn branch(condition: usize, yes: usize, no: usize) -> Exit {
    Exit::Branch {
        condition: local(condition),
        then_block: yes,
        else_block: no,
    }
}
fn call(callee: usize, args: Vec<Operand>, dest: Option<usize>) -> Op {
    Op::Call { callee, args, dest }
}
fn reserve(owner: usize, success: usize) -> Op {
    Op::ReserveTo {
        owner,
        target: number(1),
        success,
    }
}
fn unit_helper() -> SequenceFunction {
    SequenceFunction {
        name: "tidy".into(),
        params: vec![],
        locals: vec![owner(0)],
        entry: 0,
        blocks: vec![block(
            vec![Op::Empty { owner: 0 }, Op::Drop { owner: 0 }],
            Exit::Return(None),
        )],
        result: None,
        effects: vec![Effect::Alloc],
        returns: vec![ReturnAlternative::Unit],
    }
}

fn program(ty: Ty, input: Value, wrong: Value) -> SequenceModule {
    SequenceModule {
        shapes: vec![ty, Ty::U64, Ty::Bool],
        entry: 0,
        functions: vec![
            SequenceFunction {
                name: "main".into(),
                params: vec![],
                entry: 0,
                locals: vec![
                    owner(2),
                    copy(2, false),
                    copy(2, false),
                    copy(0, true),
                    copy(2, false),
                ],
                blocks: vec![
                    block(vec![Op::Empty { owner: 0 }, reserve(0, 1)], branch(1, 1, 2)),
                    block(
                        vec![Op::Push {
                            owner: 0,
                            value: lit(2, Value::Bool(true)),
                            success: 2,
                        }],
                        Exit::Goto(2),
                    ),
                    block(
                        vec![
                            Op::Copy {
                                dest: 3,
                                value: lit(0, input.clone()),
                            },
                            call(1, vec![local(3)], Some(3)),
                            call(3, vec![], None),
                            call(1, vec![local(3)], Some(3)),
                        ],
                        branch(1, 3, 4),
                    ),
                    block(
                        vec![Op::At {
                            owner: 0,
                            index: number(0),
                            dest: 4,
                        }],
                        branch(4, 4, 5),
                    ),
                    block(vec![Op::Drop { owner: 0 }], Exit::Return(Some(local(3)))),
                    block(
                        vec![Op::Drop { owner: 0 }],
                        Exit::Return(Some(lit(0, wrong))),
                    ),
                ],
                result: Some(0),
                effects: vec![Effect::Alloc],
                returns: vec![ReturnAlternative::Literal(input)],
            },
            SequenceFunction {
                name: "remember".into(),
                params: vec![0],
                entry: 0,
                locals: vec![
                    copy(0, false),
                    owner(0),
                    copy(2, true),
                    copy(0, false),
                    copy(0, false),
                    copy(0, false),
                ],
                blocks: vec![
                    block(vec![Op::Empty { owner: 1 }, reserve(1, 2)], branch(2, 1, 3)),
                    block(
                        vec![Op::Push {
                            owner: 1,
                            value: local(0),
                            success: 2,
                        }],
                        Exit::TryPop {
                            owner: 1,
                            dest: 3,
                            some_block: 2,
                            none_block: 3,
                        },
                    ),
                    block(
                        vec![call(2, vec![local(3)], Some(4)), Op::Drop { owner: 1 }],
                        Exit::Return(Some(local(4))),
                    ),
                    block(
                        vec![call(2, vec![local(0)], Some(5)), Op::Drop { owner: 1 }],
                        Exit::Return(Some(local(5))),
                    ),
                ],
                result: Some(0),
                effects: vec![Effect::Alloc],
                returns: vec![ReturnAlternative::Param(0)],
            },
            SequenceFunction {
                name: "echo".into(),
                params: vec![0],
                locals: vec![copy(0, false)],
                entry: 0,
                blocks: vec![block(vec![], Exit::Return(Some(local(0))))],
                result: Some(0),
                effects: vec![],
                returns: vec![ReturnAlternative::Param(0)],
            },
            unit_helper(),
            // Statically checked but never called: its false dynamic
            // relation is not proved by the closed entry token.
            SequenceFunction {
                name: "uncalled".into(),
                params: vec![],
                locals: vec![],
                entry: 0,
                blocks: vec![block(vec![], Exit::Return(Some(lit(2, Value::Bool(true)))))],
                result: Some(2),
                effects: vec![],
                returns: vec![ReturnAlternative::Literal(Value::Bool(false))],
            },
        ],
    }
}

fn record(n: i16, bytes: [u8; 2]) -> Value {
    Value::Record {
        name: "Entry".into(),
        fields: vec![
            Value::I16(n),
            Value::Array(bytes.into_iter().map(Value::U8).collect()),
        ],
    }
}

fn record_ty() -> Ty {
    Ty::Record {
        name: "Entry".into(),
        fields: vec![
            ("signed".into(), Ty::I16),
            ("bytes".into(), Ty::Array(Box::new(Ty::U8), 2)),
        ],
    }
}

#[test]
fn exact_reachable_helper_body_replay_and_global_growth_return_order() {
    let value = record(i16::MIN, [0, 255]);
    let m = program(record_ty(), value.clone(), record(99, [99, 99]));
    let proof = verify_sequence_module(&m).unwrap();
    assert_eq!(proof.module(), &m);
    assert_eq!(proof.normal_paths(), 8);
    assert_eq!(proof.observed_returns(), &[Some(value.clone())]);
    assert_eq!(proof.bounds().peak_owners, 2);
    assert_eq!(proof.bounds().call_depth, 3);
    let mut schedules = Vec::new();
    for row in proof.observations() {
        assert_eq!(row.return_value, Some(value.clone()));
        let mut growths = Vec::new();
        let mut returns = Vec::new();
        for event in &row.events {
            match event {
                SequenceModuleEvent::Growth { site, outcome } => {
                    growths.push((site.activation, *outcome))
                }
                SequenceModuleEvent::Return {
                    site,
                    caller,
                    arguments,
                    return_value,
                } => {
                    let actual = if site.function == 3 {
                        None
                    } else {
                        Some(value.clone())
                    };
                    assert_eq!(*return_value, actual);
                    if matches!(site.function, 1 | 2) {
                        assert_eq!(arguments, std::slice::from_ref(&value));
                        assert!(caller.is_some());
                    } else {
                        assert!(arguments.is_empty());
                    }
                    returns.push((
                        site.function,
                        site.activation,
                        caller.as_ref().map(|s| s.activation),
                    ));
                }
            }
        }
        assert_eq!(
            growths
                .iter()
                .map(|(activation, _)| *activation)
                .collect::<Vec<_>>(),
            [0, 1, 4]
        );
        assert_eq!(
            returns,
            [
                (2, 2, Some(1)),
                (1, 1, Some(0)),
                (3, 3, Some(0)),
                (2, 5, Some(4)),
                (1, 4, Some(0)),
                (0, 0, None)
            ]
        );
        assert!(matches!(row.events[0], SequenceModuleEvent::Growth { .. }));
        assert!(matches!(row.events[1], SequenceModuleEvent::Growth { .. }));
        assert!(matches!(row.events[2], SequenceModuleEvent::Return { .. }));
        assert!(matches!(row.events[5], SequenceModuleEvent::Growth { .. }));
        let schedule = growths
            .into_iter()
            .map(|(_, decision)| decision)
            .collect::<Vec<_>>();
        assert!(!schedules.contains(&schedule));
        schedules.push(schedule);
    }
    for a in [
        SequenceGrowthOutcome::Available,
        SequenceGrowthOutcome::Denied,
    ] {
        for b in [
            SequenceGrowthOutcome::Available,
            SequenceGrowthOutcome::Denied,
        ] {
            for c in [
                SequenceGrowthOutcome::Available,
                SequenceGrowthOutcome::Denied,
            ] {
                assert!(schedules.contains(&vec![a, b, c]));
            }
        }
    }
}

#[test]
fn false_reachable_helper_contract_refutes_even_when_main_value_is_correct() {
    let value = record(7, [1, 2]);
    let wrong = record(8, [1, 2]);
    let mut m = program(record_ty(), value.clone(), wrong.clone());
    m.functions[1].returns = vec![ReturnAlternative::Literal(wrong)];
    assert!(matches!(
        verify_sequence_module(&m),
        Err(SequenceModuleProofError::UnexpectedReturn { site, callers, arguments, actual })
            if site.function == 1 && site.activation == 1
            && callers.len() == 1 && callers[0].function == 0
            && arguments.as_slice() == std::slice::from_ref(&value) && actual.as_deref() == Some(&value)
    ));
}

#[test]
fn zero_leaf_and_signed_copy_values_keep_exact_types_through_calls() {
    for (ty, value, wrong) in [
        (Ty::I64, Value::I64(i64::MIN), Value::I64(i64::MAX)),
        (
            Ty::Array(Box::new(Ty::U8), 0),
            Value::Array(vec![]),
            Value::Array(vec![]),
        ),
    ] {
        let m = program(ty, value.clone(), wrong);
        let proof = verify_sequence_module(&m).unwrap();
        assert_eq!(proof.normal_paths(), 8);
        assert!(
            proof
                .observations()
                .iter()
                .all(|row| row.return_value == Some(value.clone()))
        );
    }
}

#[test]
fn repeated_calls_share_work_path_and_owner_limits() {
    let mut helper = unit_helper();
    helper.locals.push(copy(2, false));
    helper.blocks[0].ops.insert(1, reserve(0, 1));
    let m = SequenceModule {
        shapes: vec![Ty::U8, Ty::U64, Ty::Bool],
        functions: vec![
            SequenceFunction {
                name: "main".into(),
                params: vec![],
                locals: vec![],
                entry: 0,
                blocks: vec![block(
                    (0..16).map(|_| call(1, vec![], None)).collect(),
                    Exit::Return(None),
                )],
                result: None,
                effects: vec![Effect::Alloc],
                returns: vec![ReturnAlternative::Unit],
            },
            helper,
        ],
        entry: 0,
    };
    ir::check_module(&m).expect("small typed acyclic module");
    assert!(matches!(
        verify_sequence_module(&m),
        Err(SequenceModuleProofError::ResourceLimit)
    ));
}
