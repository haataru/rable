//! Independent ordinary copy-call observations over explicit finite
//! response schedules. This fixture has no host or storage operation.
use rable_mir::Ty;
use rable_mir::owned_sequence::{
    self as ir, Block, Effect, Exit, LocalDecl, LocalKind, Op, Operand, ReturnAlternative,
    SequenceFunction, SequenceModule, Value,
};
use rable_semantics::owned_sequence_reference::{
    Event, Fault, Incomplete, ModuleArgument, ModuleCompletion, ModuleEvent, ModuleRejected,
    ModuleReport, ModuleResult, run_module,
};
use rable_semantics::resource_reference::ReserveResponse as R;

const FUEL: u64 = 65_536;
const ROOT: usize = 0;
const SAVE: usize = 1;
const ECHO: usize = 2;
const UNIT: usize = 3;

const OWNER: usize = 0;

fn copied_arg(arg: &ModuleArgument) -> Value {
    match arg {
        ModuleArgument::Copy(value) => value.value.clone(),
        ModuleArgument::Take(_) | ModuleArgument::Share(_) | ModuleArgument::Mut(_) => {
            panic!("unexpected resource actual in copy-only fixture")
        }
    }
}

fn copied_result(result: &ModuleResult) -> Option<Value> {
    match result {
        ModuleResult::Unit => None,
        ModuleResult::Copy(value) => Some(value.value.clone()),
        ModuleResult::Owner(_) => panic!("unexpected owner result in copy-only fixture"),
    }
}

fn local(kind: LocalKind, mutable: bool) -> LocalDecl {
    LocalDecl { kind, mutable }
}

fn lit(shape: usize, value: Value) -> Operand {
    Operand::Literal { shape, value }
}

fn intern(shapes: &mut Vec<Ty>, ty: Ty) -> usize {
    if let Some(i) = shapes.iter().position(|t| t == &ty) {
        i
    } else {
        let i = shapes.len();
        shapes.push(ty);
        i
    }
}

fn program(ty: Ty, input: Value, fallback: Value) -> SequenceModule {
    let mut shapes = vec![ty];
    let bool = intern(&mut shapes, Ty::Bool);
    let u64 = intern(&mut shapes, Ty::U64);
    let size = |n| lit(u64, Value::U64(n));
    let alloc = vec![Effect::Alloc];
    let root = SequenceFunction {
        name: "main".into(),
        params: vec![],
        locals: vec![
            local(
                LocalKind::Owner(rable_mir::owned_sequence::OwnerType::vector(0)),
                true,
            ),
            local(LocalKind::Value(bool), true),
            local(LocalKind::Value(0), true),
        ],
        entry: 0,
        blocks: vec![Block {
            ops: vec![
                Op::Empty { owner: OWNER },
                Op::ReserveTo {
                    owner: OWNER,
                    target: size(1),
                    success: 1,
                },
                Op::Copy {
                    dest: 2,
                    value: lit(0, input.clone()),
                },
                Op::Push {
                    owner: OWNER,
                    value: Operand::Local(2),
                    success: 1,
                },
                // Read the old value of local2 before overwriting it with
                // the result, then call again with the updated value.
                Op::Call {
                    callee: SAVE,
                    args: vec![ir::CallArg::Copy(Operand::Local(2))],
                    dest: ir::CallDest::Copy(2),
                },
                Op::Call {
                    callee: SAVE,
                    args: vec![ir::CallArg::Copy(Operand::Local(2))],
                    dest: ir::CallDest::Copy(2),
                },
                Op::Call {
                    callee: UNIT,
                    args: vec![],
                    dest: ir::CallDest::Unit,
                },
                Op::Drop { owner: OWNER },
            ],
            exit: Exit::Return(Some(Operand::Local(2))),
        }],
        result: ir::FunctionResult::Copy(0),
        effects: alloc.clone(),
        returns: ir::ReturnRelation::Copy(vec![
            ReturnAlternative::Literal(input.clone()),
            ReturnAlternative::Literal(fallback.clone()),
        ]),
    };
    let save = SequenceFunction {
        name: "save".into(),
        params: vec![0],
        locals: vec![
            local(LocalKind::Value(0), false),
            local(
                LocalKind::Owner(rable_mir::owned_sequence::OwnerType::vector(0)),
                true,
            ),
            local(LocalKind::Value(bool), true),
            local(LocalKind::Value(0), false),
            local(LocalKind::Value(0), true),
        ],
        entry: 0,
        blocks: vec![
            Block {
                ops: vec![
                    Op::Empty { owner: 1 },
                    // No-op reserve remains deterministic and consumes
                    // none of the module's actual growth responses.
                    Op::ReserveTo {
                        owner: 1,
                        target: size(0),
                        success: 2,
                    },
                    Op::ReserveTo {
                        owner: 1,
                        target: size(1),
                        success: 2,
                    },
                    Op::Push {
                        owner: 1,
                        value: Operand::Local(0),
                        success: 2,
                    },
                ],
                exit: Exit::TryPop {
                    owner: 1,
                    dest: 3,
                    some_block: 1,
                    none_block: 2,
                },
            },
            Block {
                ops: vec![Op::Copy {
                    dest: 4,
                    value: Operand::Local(3),
                }],
                exit: Exit::Goto(3),
            },
            Block {
                ops: vec![Op::Copy {
                    dest: 4,
                    value: lit(0, fallback.clone()),
                }],
                exit: Exit::Goto(3),
            },
            Block {
                ops: vec![
                    // Here both parent activations still own a sequence.
                    Op::Call {
                        callee: ECHO,
                        args: vec![ir::CallArg::Copy(Operand::Local(4))],
                        dest: ir::CallDest::Copy(4),
                    },
                    Op::Drop { owner: 1 },
                ],
                exit: Exit::Return(Some(Operand::Local(4))),
            },
        ],
        result: ir::FunctionResult::Copy(0),
        effects: alloc,
        returns: ir::ReturnRelation::Copy(vec![
            ReturnAlternative::Param(0),
            ReturnAlternative::Literal(fallback),
        ]),
    };
    let echo = SequenceFunction {
        name: "echo".into(),
        params: vec![0],
        locals: vec![local(LocalKind::Value(0), false)],
        entry: 0,
        blocks: vec![Block {
            ops: vec![],
            exit: Exit::Return(Some(Operand::Local(0))),
        }],
        result: ir::FunctionResult::Copy(0),
        effects: vec![],
        returns: ir::ReturnRelation::Copy(vec![ReturnAlternative::Param(0)]),
    };
    let unit = SequenceFunction {
        name: "unit".into(),
        params: vec![],
        locals: vec![],
        entry: 0,
        blocks: vec![Block {
            ops: vec![],
            exit: Exit::Return(None),
        }],
        result: ir::FunctionResult::Unit,
        effects: vec![],
        returns: ir::ReturnRelation::Unit,
    };
    SequenceModule {
        shapes,
        functions: vec![root, save, echo, unit],
        entry: ROOT,
    }
}

fn replay(report: &ModuleReport, input: &Value, fallback: &Value, schedule: &[R; 3]) {
    let first = if schedule[1] == R::Available {
        input
    } else {
        fallback
    };
    let second = if schedule[2] == R::Available {
        first
    } else {
        fallback
    };
    assert_eq!(
        report.completion,
        ModuleCompletion::Returned(Some(second.clone()))
    );
    assert_eq!(report.reserves_consumed, 3);
    assert_eq!(report.peak_depth, 3);
    // Dynamic replay visits two activations of save and echo, not just
    // the static graph size. A block/terminator is counted once per visit.
    assert_eq!(report.executed_work, 32);
    assert_eq!(report.peak_locals, 9);
    assert_eq!(report.peak_owners, 2);
    assert!(report.live.is_empty());
    let root_frame = report
        .steps
        .iter()
        .find(|step| {
            step.site.activation == 0
                && matches!(step.event, ModuleEvent::Call { callee: SAVE, .. })
        })
        .unwrap()
        .live[0]
        .clone();
    assert_eq!(
        root_frame.owner.capacity,
        u64::from(schedule[0] == R::Available)
    );
    assert_eq!(
        root_frame.owner.initialized,
        if schedule[0] == R::Available {
            vec![input.clone()]
        } else {
            vec![]
        }
    );
    let mut enters = Vec::new();
    let mut returns = Vec::new();
    let mut growth = Vec::new();
    let mut retired = Vec::new();
    let mut pops = Vec::new();
    let mut resumes = Vec::new();
    for step in &report.steps {
        let a = step.site.activation;
        let f = step.site.function;
        if a != ROOT {
            assert!(
                step.live.contains(&root_frame),
                "caller frame changed while suspended: {step:?}"
            );
        }
        if f == ECHO {
            let enter = report
                .steps
                .iter()
                .find(|row| {
                    row.site.activation == a && matches!(row.event, ModuleEvent::Enter { .. })
                })
                .unwrap();
            assert_eq!(
                step.live, enter.live,
                "nested copy-only helper changed suspended frame"
            );
        }
        match &step.event {
            ModuleEvent::Enter { caller, arguments } => {
                enters.push((
                    a,
                    f,
                    caller.map(|s| (s.activation, s.function, s.block, s.op)),
                    arguments.iter().map(copied_arg).collect::<Vec<_>>(),
                ));
            }
            ModuleEvent::Return {
                caller,
                arguments,
                value,
                relation_holds,
            } => {
                assert!(*relation_holds);
                returns.push((
                    a,
                    f,
                    caller.map(|s| (s.activation, s.function, s.block, s.op)),
                    arguments.iter().map(copied_arg).collect::<Vec<_>>(),
                    copied_result(value),
                ));
            }
            ModuleEvent::Operation(Event::Reserve {
                response: Some(r), ..
            }) => growth.push((a, *r)),
            ModuleEvent::Operation(Event::TryPop { old, .. }) => {
                pops.push((a, old.as_ref().map(|v| v.value.clone())));
                let owner = step.live.iter().find(|s| s.activation == a).unwrap();
                assert!(owner.owner.initialized.is_empty());
                assert_eq!(
                    owner.owner.capacity,
                    u64::from(schedule[if a == 1 { 1 } else { 2 }] == R::Available)
                );
            }
            ModuleEvent::Operation(Event::Drop { retired: old }) => retired.push((a, old.id)),
            ModuleEvent::Resume {
                callee_activation,
                dest,
                value,
            } => resumes.push((
                a,
                *callee_activation,
                dest.copy_dest().expect("copy-only result destination"),
                copied_result(value),
            )),
            _ => (),
        }
    }
    let s0 = Some((0, ROOT, 0, Some(4)));
    let s1 = Some((1, SAVE, 3, Some(0)));
    let s2 = Some((0, ROOT, 0, Some(5)));
    let s3 = Some((3, SAVE, 3, Some(0)));
    let s4 = Some((0, ROOT, 0, Some(6)));
    assert_eq!(
        enters,
        vec![
            (0, ROOT, None, vec![]),
            (1, SAVE, s0, vec![input.clone()]),
            (2, ECHO, s1, vec![first.clone()]),
            (3, SAVE, s2, vec![first.clone()]),
            (4, ECHO, s3, vec![second.clone()]),
            (5, UNIT, s4, vec![]),
        ]
    );
    assert_eq!(
        returns,
        vec![
            (2, ECHO, s1, vec![first.clone()], Some(first.clone())),
            (1, SAVE, s0, vec![input.clone()], Some(first.clone())),
            (4, ECHO, s3, vec![second.clone()], Some(second.clone())),
            (3, SAVE, s2, vec![first.clone()], Some(second.clone())),
            (5, UNIT, s4, vec![], None),
            (0, ROOT, None, vec![], Some(second.clone())),
        ]
    );
    assert_eq!(
        resumes,
        vec![
            (1, 2, Some(4), Some(first.clone())),
            (0, 1, Some(2), Some(first.clone())),
            (3, 4, Some(4), Some(second.clone())),
            (0, 3, Some(2), Some(second.clone())),
            (0, 5, None, None),
        ]
    );
    assert_eq!(
        growth,
        [(0, schedule[0]), (1, schedule[1]), (3, schedule[2])]
    );
    assert_eq!(
        pops,
        [
            (
                1,
                if schedule[1] == R::Available {
                    Some(input.clone())
                } else {
                    None
                }
            ),
            (
                3,
                if schedule[2] == R::Available {
                    Some(first.clone())
                } else {
                    None
                }
            )
        ]
    );
    assert_eq!(
        retired.iter().map(|(a, _)| *a).collect::<Vec<_>>(),
        [1, 3, 0]
    );
    assert_ne!(retired[0].1, retired[1].1);
    assert_ne!(retired[0].1, retired[2].1);
    assert_ne!(retired[1].1, retired[2].1);
}

fn record(tick: u64, reading: i16) -> Value {
    Value::Record {
        name: "Sample".into(),
        fields: vec![Value::U64(tick), Value::I16(reading)],
    }
}

#[test]
fn nested_and_repeated_copy_calls_match_exact_reference_observations() {
    let cases = [
        (Ty::I16, Value::I16(i16::MIN), Value::I16(i16::MAX)),
        (Ty::Bool, Value::Bool(true), Value::Bool(false)),
        (
            Ty::Array(Box::new(Ty::U64), 0),
            Value::Array(vec![]),
            Value::Array(vec![]),
        ),
        (
            Ty::Record {
                name: "Sample".into(),
                fields: vec![("tick".into(), Ty::U64), ("reading".into(), Ty::I16)],
            },
            record(9, -7),
            record(0, 0),
        ),
    ];
    for (ty, a, b) in cases {
        let p = program(ty, a.clone(), b.clone());
        for x in [R::Available, R::Denied] {
            for y in [R::Available, R::Denied] {
                for z in [R::Available, R::Denied] {
                    let responses = [x, y, z];
                    replay(
                        &run_module(&p, &responses, FUEL).unwrap(),
                        &a,
                        &b,
                        &responses,
                    );
                }
            }
        }
    }
}

#[test]
fn helper_postcondition_is_checked_before_caller_activation_resumes() {
    let mut p = program(Ty::U8, Value::U8(42), Value::U8(9));
    // The main's relation allows 9, but helper's false contract still
    // terminates this concrete replay before the caller can use it.
    p.functions[SAVE].returns = ir::ReturnRelation::Copy(vec![ReturnAlternative::Param(0)]);
    let r = run_module(&p, &[R::Available, R::Denied, R::Available], FUEL).unwrap();
    let ModuleCompletion::Postcondition { site } = r.completion else {
        panic!("{r:?}")
    };
    assert_eq!(
        (site.function, site.activation, site.block, site.op),
        (SAVE, 1, 3, None)
    );
    assert_eq!(r.reserves_consumed, 2);
    let step = r.steps.last().unwrap();
    assert_eq!(step.site, site);
    let ModuleEvent::Return {
        arguments,
        value,
        relation_holds,
        ..
    } = &step.event
    else {
        panic!()
    };
    assert!(!relation_holds);
    assert_eq!(copied_arg(&arguments[0]), Value::U8(42));
    assert_eq!(copied_result(value), Some(Value::U8(9)));
    // Callee has performed its own normal cleanup; suspended root remains.
    assert_eq!(r.live.len(), 1);
    assert_eq!(r.live[0].activation, ROOT);
    assert_eq!(r.live[0].owner.initialized, [Value::U8(42)]);
}

#[test]
fn resource_bounds_and_missing_responses_are_not_ordinary_outcomes() {
    let mut p = program(Ty::U8, Value::U8(42), Value::U8(9));
    let full = run_module(&p, &[R::Available; 3], FUEL).unwrap();
    let truncated = run_module(&p, &[R::Available; 3], full.fuel_used - 1).unwrap();
    assert_eq!(
        truncated.completion,
        ModuleCompletion::Incomplete(Incomplete::Fuel)
    );
    assert!(
        truncated
            .steps
            .iter()
            .any(|step| step.site.function == SAVE
                && matches!(step.event, ModuleEvent::Return { .. }))
    );
    assert!(
        !truncated
            .steps
            .iter()
            .any(|step| step.site.function == ROOT
                && matches!(step.event, ModuleEvent::Return { .. }))
    );
    let r = run_module(&p, &[R::Available], FUEL).unwrap();
    assert_eq!(
        r.completion,
        ModuleCompletion::Incomplete(Incomplete::MissingReserveResponse)
    );
    assert_eq!(r.live.len(), 2);
    assert_eq!(r.live[0].owner.initialized, [Value::U8(42)]);
    assert_eq!(r.live[1].owner.capacity, 0);
    assert_eq!(
        run_module(&p, &[], 1).unwrap().completion,
        ModuleCompletion::Incomplete(Incomplete::Fuel)
    );
    let u64 = p.shapes.iter().position(|ty| ty == &Ty::U64).unwrap();
    let Op::ReserveTo { target, .. } = &mut p.functions[SAVE].blocks[0].ops[2] else {
        panic!()
    };
    *target = lit(u64, Value::U64(65));
    assert_eq!(
        run_module(&p, &[R::Available, R::Denied], FUEL)
            .unwrap()
            .completion,
        ModuleCompletion::Incomplete(Incomplete::OutsideProfile)
    );
    p.functions[SAVE].blocks[0].ops[2] = Op::ReserveTo {
        owner: 1,
        target: lit(u64, Value::U64(1)),
        success: 2,
    };
    let mut bad_index = p.clone();
    bad_index.functions[SAVE].blocks[0].ops.push(Op::At {
        owner: 1,
        index: lit(u64, Value::U64(1)),
        dest: 4,
    });
    assert_eq!(
        run_module(&bad_index, &[R::Available, R::Available], FUEL)
            .unwrap()
            .completion,
        ModuleCompletion::Fault(Fault::IndexOutsidePrefix)
    );
}

#[test]
fn module_malformed_graphs_and_legacy_call_admission_reject() {
    let p = program(Ty::U8, Value::U8(42), Value::U8(9));
    let f = &p.functions[ROOT];
    let legacy = ir::SequenceProgram {
        shapes: p.shapes.clone(),
        locals: f.locals.clone(),
        entry: f.entry,
        blocks: f.blocks.clone(),
        result: f.result.copy_result().unwrap(),
    };
    assert!(rable_semantics::owned_sequence_reference::run(&legacy, &[], FUEL).is_err());
    let mut owner_actual = p.clone();
    let Op::Call { args, .. } = &mut owner_actual.functions[ROOT].blocks[0].ops[4] else {
        panic!()
    };
    args[0] = ir::CallArg::Copy(Operand::Local(OWNER));
    let mut owner_dest = p.clone();
    let Op::Call { dest, .. } = &mut owner_dest.functions[ROOT].blocks[0].ops[4] else {
        panic!()
    };
    *dest = ir::CallDest::Copy(OWNER);
    let mut wrong_effect = p.clone();
    wrong_effect.functions[ROOT].effects.clear();
    let mut dropped = p.clone();
    dropped.functions[SAVE].blocks[3].ops.pop();
    let mut recursion = p.clone();
    let Op::Call { callee, .. } = &mut recursion.functions[SAVE].blocks[3].ops[0] else {
        panic!()
    };
    *callee = SAVE;
    let mut param_mutable = p.clone();
    param_mutable.functions[ECHO].locals[0].mutable = true;
    for malformed in [
        owner_actual,
        owner_dest,
        wrong_effect,
        dropped,
        recursion,
        param_mutable,
    ] {
        assert!(matches!(
            run_module(&malformed, &[], FUEL),
            Err(ModuleRejected::Structural(_))
        ));
    }
    // Uncalled functions receive static checks, not a proof of arbitrary
    // input relations. This structurally valid but false contract is never
    // consulted by this closed root's actual executions.
    let mut uncalled = p.clone();
    let mut unreachable = uncalled.functions[ECHO].clone();
    unreachable.name = "unused".into();
    unreachable.returns = ir::ReturnRelation::Copy(vec![ReturnAlternative::Literal(Value::U8(0))]);
    uncalled.functions.push(unreachable);
    let r = run_module(&uncalled, &[R::Available; 3], FUEL).unwrap();
    assert_eq!(
        r.completion,
        ModuleCompletion::Returned(Some(Value::U8(42)))
    );
    assert!(
        r.steps
            .iter()
            .all(|step| step.site.function < uncalled.functions.len() - 1)
    );
}
