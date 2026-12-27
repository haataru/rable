use rable_logic::{
    SequenceGrowthOutcome, SequenceModuleArgument, SequenceModuleEvent, SequenceModuleObservation,
    SequenceModuleProofError, SequenceModuleResult, SequenceModuleSite, SequenceOwnerSnapshot,
    SequenceSite, VerifiedSequenceModule, verify_sequence_module,
};
use rable_mir::Ty;
use rable_mir::owned_sequence::{
    self as ir, Block, Effect, Exit, LocalDecl, LocalKind, Op, Operand, ReturnAlternative,
    SequenceFunction, SequenceModule, Value,
};

use rable_semantics::owned_sequence_reference::{
    Event, Identity, Incomplete, ModuleArgument, ModuleCompletion, ModuleEvent, ModuleRejected,
    ModuleReport, ModuleResult, ModuleSite, Snapshot, TypedValue, run_module,
};
use rable_semantics::resource_reference::ReserveResponse as R;
use std::collections::{BTreeMap, BTreeSet};

// Do not seed the independent interpreter with the proof's reported
// schedules. Discover every demanded response by replaying the reference
// until it requests one, then extend that prefix in both ordinary ways.
fn reference_leaves(module: &SequenceModule) -> Vec<ModuleReport> {
    let mut pending = vec![vec![]];
    let mut leaves = Vec::new();
    while let Some(schedule) = pending.pop() {
        let report = run_module(module, &schedule, ir::MAX_WORK as u64).unwrap();
        assert_eq!(report.reserves_consumed, schedule.len());
        match report.completion {
            ModuleCompletion::Incomplete(Incomplete::MissingReserveResponse) => {
                assert!(schedule.len() < 8, "fixture schedule-tree bound");
                for decision in [R::Available, R::Denied] {
                    let mut next = schedule.clone();
                    next.push(decision);
                    pending.push(next);
                }
            }
            ModuleCompletion::Returned(_) | ModuleCompletion::Postcondition { .. } => {
                leaves.push(report)
            }
            ref other => panic!("incomplete or faulty reference leaf: {other:?}"),
        }
    }
    leaves
}

fn proof_site(site: ModuleSite) -> SequenceModuleSite {
    SequenceModuleSite {
        function: site.function,
        activation: site.activation,
        site: SequenceSite {
            block: site.block,
            op: site.op,
        },
    }
}

fn copy_argument(arg: &ModuleArgument) -> &TypedValue {
    match arg {
        ModuleArgument::Copy(v) => v,
        ModuleArgument::Take(_) | ModuleArgument::Share(_) | ModuleArgument::Mut(_) => {
            panic!("copy teaching profile received resource argument")
        }
    }
}

fn copy_result(value: &ModuleResult) -> Option<&TypedValue> {
    match value {
        ModuleResult::Unit => None,
        ModuleResult::Copy(v) => Some(v),
        ModuleResult::Owner(_) => panic!("copy teaching profile received owner return"),
    }
}

fn snapshot(s: &Snapshot) -> SequenceOwnerSnapshot {
    SequenceOwnerSnapshot {
        identity: s.id.generation(),
        shape: s.shape,
        flavor: s.flavor,
        capacity: s.capacity,
        prefix: s.initialized.clone(),
    }
}

fn argument(arg: &ModuleArgument) -> SequenceModuleArgument {
    match arg {
        ModuleArgument::Copy(v) => SequenceModuleArgument::Copy {
            shape: v.shape,
            value: v.value.clone(),
        },
        ModuleArgument::Take(s) => SequenceModuleArgument::Take(snapshot(s)),
        ModuleArgument::Share(_) | ModuleArgument::Mut(_) => panic!("old fixture received a loan"),
    }
}

fn outcome(result: &ModuleResult) -> SequenceModuleResult {
    match result {
        ModuleResult::Unit => SequenceModuleResult::Unit,
        ModuleResult::Copy(v) => SequenceModuleResult::Copy {
            shape: v.shape,
            value: v.value.clone(),
        },
        ModuleResult::Owner(s) => SequenceModuleResult::Owner(snapshot(s)),
    }
}

fn return_shapes(
    module: &SequenceModule,
    site: ModuleSite,
    args: &[ModuleArgument],
    result: &ModuleResult,
) {
    let function = &module.functions[site.function];
    let validate_owner = |snapshot: &Snapshot| {
        let ty = &module.shapes[snapshot.shape];
        assert!(snapshot.initialized.len() as u64 <= snapshot.capacity);
        assert!(snapshot.capacity <= ir::shape(ty).unwrap().cap);
        for value in &snapshot.initialized {
            ir::validate_value(ty, value).unwrap();
        }
    };
    assert_eq!(function.params.len(), args.len());
    for (param, arg) in function.params.iter().zip(args) {
        let kind = match arg {
            ModuleArgument::Copy(v) => {
                ir::validate_value(&module.shapes[v.shape], &v.value).unwrap();
                LocalKind::Value(v.shape)
            }
            ModuleArgument::Take(s) => {
                validate_owner(s);
                LocalKind::Owner(s.owner_type())
            }
            ModuleArgument::Share(_) | ModuleArgument::Mut(_) => {
                panic!("old fixture received a loan")
            }
        };
        assert_eq!(function.locals[*param].kind, kind);
    }
    let kind = match result {
        ModuleResult::Unit => ir::FunctionResult::Unit,
        ModuleResult::Copy(v) => {
            ir::validate_value(&module.shapes[v.shape], &v.value).unwrap();
            ir::FunctionResult::Copy(v.shape)
        }
        ModuleResult::Owner(s) => {
            validate_owner(s);
            ir::FunctionResult::Owner(s.owner_type())
        }
    };
    assert_eq!(function.result, kind);
}

fn project(module: &SequenceModule, report: &ModuleReport) -> SequenceModuleObservation {
    let ModuleCompletion::Returned(ref returned) = report.completion else {
        panic!("expected normal complete reference path")
    };
    let mut events = Vec::new();
    let mut active = Vec::new();
    for step in &report.steps {
        match &step.event {
            ModuleEvent::Enter { caller, arguments } => {
                active.push((step.site, caller, arguments));
            }
            ModuleEvent::Operation(Event::Reserve {
                response: Some(response),
                ..
            }) => {
                events.push(SequenceModuleEvent::Growth {
                    site: proof_site(step.site),
                    outcome: match response {
                        R::Available => SequenceGrowthOutcome::Available,
                        R::Denied => SequenceGrowthOutcome::Denied,
                    },
                });
            }
            ModuleEvent::Call {
                callee,
                callee_activation,
                arguments,
                dest,
            } if matches!(
                module.functions[*callee].result,
                ir::FunctionResult::Owner(_)
            ) || arguments
                .iter()
                .any(|arg| matches!(arg, ModuleArgument::Take(_))) =>
            {
                events.push(SequenceModuleEvent::OwnerCall {
                    site: proof_site(step.site),
                    callee: *callee,
                    callee_activation: *callee_activation,
                    arguments: arguments.iter().map(argument).collect(),
                    dest: *dest,
                });
            }
            ModuleEvent::Return {
                caller,
                arguments,
                value,
                relation_holds,
            } => {
                assert!(relation_holds);
                let (entered, entered_caller, entered_arguments) = active.pop().unwrap();
                assert_eq!(
                    (entered.function, entered.activation),
                    (step.site.function, step.site.activation)
                );
                assert_eq!(entered_caller, caller);
                assert_eq!(entered_arguments, arguments);
                return_shapes(module, step.site, arguments, value);
                events.push(SequenceModuleEvent::Return {
                    site: proof_site(step.site),
                    caller: caller.map(proof_site),
                    arguments: arguments.iter().map(argument).collect(),
                    return_value: outcome(value),
                });
            }
            ModuleEvent::LoanStart { .. }
            | ModuleEvent::LoanEnd { .. }
            | ModuleEvent::Operation(
                Event::TextConversion { .. }
                | Event::TextLen { .. }
                | Event::TextAt { .. }
                | Event::TextAppend { .. },
            ) => {
                panic!("old fixture received a loan event")
            }
            _ => {}
        }
    }
    assert!(active.is_empty());
    assert!(report.live.is_empty());
    let Some(SequenceModuleEvent::Return {
        site,
        caller,
        return_value,
        ..
    }) = events.last()
    else {
        panic!("missing completed root return")
    };
    assert_eq!(site.function, module.entry);
    assert_eq!(site.activation, 0);
    assert_eq!(caller, &None);
    assert_eq!(
        match return_value {
            SequenceModuleResult::Unit => None,
            SequenceModuleResult::Copy { value, .. } => Some(value),
            SequenceModuleResult::Owner(_) => panic!("root cannot return owner"),
        },
        returned.as_ref()
    );
    SequenceModuleObservation {
        events,
        return_value: returned.clone(),
    }
}

fn compare_relation(module: &SequenceModule, proof: &VerifiedSequenceModule) {
    let reports = reference_leaves(module);
    let mut expected = reports
        .iter()
        .map(|report| project(module, report))
        .collect::<Vec<_>>();
    assert_eq!(expected.len(), proof.normal_paths());
    for row in proof.observations() {
        let index = expected
            .iter()
            .position(|actual| actual == row)
            .expect("exact ordered proof/reference event relation");
        expected.swap_remove(index);
    }
    assert!(expected.is_empty());
    for report in &reports {
        assert!(report.peak_owners <= proof.bounds().peak_owners);
        assert!(report.peak_cells <= proof.bounds().peak_cells as u64);
        assert!(report.peak_locals <= proof.bounds().peak_locals);
        assert!(report.peak_depth <= proof.bounds().call_depth);
        // The deliberately false uncalled helper is not a proved summary.
        assert!(report.steps.iter().all(|step| step.site.function != 4));
    }
}

fn decl(kind: LocalKind, mutable: bool) -> LocalDecl {
    LocalDecl { kind, mutable }
}
fn owner(shape: usize) -> LocalDecl {
    decl(LocalKind::Owner(ir::OwnerType::vector(shape)), true)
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
    Op::Call {
        callee,
        args: args.into_iter().map(ir::CallArg::Copy).collect(),
        dest: ir::CallDest::from_copy(dest),
    }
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
        result: ir::FunctionResult::Unit,
        effects: vec![Effect::Alloc],
        returns: ir::ReturnRelation::Unit,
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
                result: ir::FunctionResult::Copy(0),
                effects: vec![Effect::Alloc],
                returns: ir::ReturnRelation::Copy(vec![ReturnAlternative::Literal(input)]),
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
                result: ir::FunctionResult::Copy(0),
                effects: vec![Effect::Alloc],
                returns: ir::ReturnRelation::Copy(vec![ReturnAlternative::Param(0)]),
            },
            SequenceFunction {
                name: "echo".into(),
                params: vec![0],
                locals: vec![copy(0, false)],
                entry: 0,
                blocks: vec![block(vec![], Exit::Return(Some(local(0))))],
                result: ir::FunctionResult::Copy(0),
                effects: vec![],
                returns: ir::ReturnRelation::Copy(vec![ReturnAlternative::Param(0)]),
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
                result: ir::FunctionResult::Copy(2),
                effects: vec![],
                returns: ir::ReturnRelation::Copy(vec![ReturnAlternative::Literal(Value::Bool(
                    false,
                ))]),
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
    compare_relation(&m, &proof);
    let mut schedules = Vec::new();
    for row in proof.observations() {
        assert_eq!(row.return_value, Some(value.clone()));
        let mut growths = Vec::new();
        let mut returns = Vec::new();
        for event in &row.events {
            match event {
                SequenceModuleEvent::OwnerCall { .. }
                | SequenceModuleEvent::LoanStart { .. }
                | SequenceModuleEvent::LoanEnd { .. }
                | SequenceModuleEvent::TextConversion { .. } => {
                    panic!("copy-only fixture has no resource call")
                }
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
                        SequenceModuleResult::Unit
                    } else {
                        SequenceModuleResult::Copy {
                            shape: 0,
                            value: value.clone(),
                        }
                    };
                    assert_eq!(*return_value, actual);
                    if matches!(site.function, 1 | 2) {
                        assert_eq!(
                            arguments,
                            &[SequenceModuleArgument::Copy {
                                shape: 0,
                                value: value.clone()
                            }]
                        );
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
    m.functions[1].returns = ir::ReturnRelation::Copy(vec![ReturnAlternative::Literal(wrong)]);
    let Err(SequenceModuleProofError::UnexpectedReturn {
        site,
        callers,
        arguments,
        actual,
    }) = verify_sequence_module(&m)
    else {
        panic!("expected reachable helper refutation")
    };
    assert_eq!((site.function, site.activation), (1, 1));
    assert_eq!(callers.len(), 1);
    assert_eq!(callers[0].function, 0);
    assert_eq!(arguments.as_slice(), std::slice::from_ref(&value));
    assert_eq!(actual.as_deref(), Some(&value));

    // Independent replay stops at the actual bad helper in every demanded
    // schedule, rather than reaching main's correct declared return.
    let reports = reference_leaves(&m);
    assert_eq!(reports.len(), 4);
    let mut located = false;
    for report in reports {
        let ModuleCompletion::Postcondition { site: stopped } = report.completion else {
            panic!("expected helper postcondition failure")
        };
        let last = report.steps.last().unwrap();
        assert_eq!(last.site, stopped);
        let ModuleEvent::Return {
            caller,
            arguments: args,
            value: returned,
            relation_holds,
        } = &last.event
        else {
            panic!("missing located actual return")
        };
        assert!(!relation_holds);
        return_shapes(&m, stopped, args, returned);
        assert_eq!((stopped.function, stopped.activation), (1, 1));
        assert_eq!(caller.map(proof_site), Some(callers[0]));
        assert_eq!(
            args.iter()
                .map(|v| &copy_argument(v).value)
                .collect::<Vec<_>>(),
            arguments.iter().collect::<Vec<_>>()
        );
        assert_eq!(copy_result(returned).map(|v| &v.value), actual.as_deref());
        assert!(report.steps.iter().all(
            |step| !matches!(step.event, ModuleEvent::Return { .. }) || step.site.function != 0
        ));
        located |= proof_site(stopped) == site;
    }
    assert!(
        located,
        "proof refutation site appears in an independent leaf"
    );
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
        compare_relation(&m, &proof);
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
                result: ir::FunctionResult::Unit,
                effects: vec![Effect::Alloc],
                returns: ir::ReturnRelation::Unit,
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

#[test]
fn uncalled_false_relation_is_not_proved_but_malformed_unreachable_metadata_rejects() {
    let mut m = program(record_ty(), record(7, [1, 2]), record(8, [2, 1]));
    let proof = verify_sequence_module(&m).unwrap();
    assert!(
        proof
            .observations()
            .iter()
            .flat_map(|row| &row.events)
            .all(|event| {
                let site = match event {
                    SequenceModuleEvent::Growth { site, .. }
                    | SequenceModuleEvent::Return { site, .. }
                    | SequenceModuleEvent::OwnerCall { site, .. } => site,
                    SequenceModuleEvent::LoanStart { .. }
                    | SequenceModuleEvent::LoanEnd { .. }
                    | SequenceModuleEvent::TextConversion { .. } => {
                        panic!("old fixture received a loan")
                    }
                };
                site.function != 4
            })
    );
    // A false but well-typed relation can remain uncalled. A malformed
    // relation cannot be excused even in the same unreachable declaration.
    m.functions[4].returns =
        ir::ReturnRelation::Copy(vec![ReturnAlternative::Literal(Value::U64(7))]);
    let Err(SequenceModuleProofError::Structural(proof_error)) = verify_sequence_module(&m) else {
        panic!("expected structural rejection")
    };
    let Err(ModuleRejected::Structural(reference_error)) = run_module(&m, &[], ir::MAX_WORK as u64)
    else {
        panic!("expected same independent admission gate")
    };
    assert_eq!(proof_error, reference_error);
    assert_eq!(proof_error.function, Some(4));
}

const RECORD_TEACHING: &str =
    include_str!("../../../tests/spec/owned-sequence-copy-helpers/record_replay.rb.txt");
const SCALAR_TEACHING: &str =
    include_str!("../../../tests/spec/owned-sequence-copy-helpers/scalar_and_unit.rb.txt");
const TEACHING_TRACE: &str =
    include_str!("../../../tests/spec/owned-sequence-copy-helpers/reference.trace");
const RECORD_TRANSFER: &str =
    include_str!("../../../tests/spec/owned-sequence-owner-transfer/record_transfer.rb.txt");
const SCALAR_TRANSFER: &str =
    include_str!("../../../tests/spec/owned-sequence-owner-transfer/scalar_transfer.rb.txt");
const TRANSFER_TRACE: &str =
    include_str!("../../../tests/spec/owned-sequence-owner-transfer/reference.trace");

fn lower_teaching(source: &str) -> SequenceModule {
    let ast = rable_syntax::parse(source).expect("teaching syntax");
    assert!(
        ir::lower_source(&ast).is_err(),
        "module must use separate source route"
    );
    ir::lower_module(&ast).unwrap_or_else(|d| panic!("teaching module source: {d:?}"))
}

fn teaching_shape(ty: &Ty) -> &'static str {
    match ty {
        Ty::I16 => "i16",
        Ty::U16 => "u16",
        Ty::U64 => "u64",
        Ty::Bool => "bool",
        Ty::Array(element, 0) if **element == Ty::U8 => "empty_u8",
        Ty::Record { name, fields } => {
            assert!(name.contains("Sample"));
            assert_eq!(
                fields,
                &[
                    ("tick".into(), Ty::U64),
                    ("reading".into(), Ty::I16),
                    ("tags".into(), Ty::Array(Box::new(Ty::U8), 2)),
                ]
            );
            "sample"
        }
        other => panic!("unexpected teaching shape {other:?}"),
    }
}

fn teaching_value(module: &SequenceModule, shape: usize, value: &Value) -> String {
    ir::validate_value(&module.shapes[shape], value).unwrap();
    let label = teaching_shape(&module.shapes[shape]);
    match value {
        Value::U16(n) => format!("{label}({n})"),
        Value::I16(n) => format!("{label}({n})"),
        Value::U64(n) => format!("{label}({n})"),
        Value::Bool(v) => format!("b{}", u8::from(*v)),
        Value::Array(values) => {
            assert_eq!(label, "empty_u8");
            assert!(values.is_empty());
            "a()".into()
        }
        Value::Record { fields, .. } => {
            let [Value::U64(tick), Value::I16(reading), Value::Array(tags)] = fields.as_slice()
            else {
                panic!("unexpected record shape {fields:?}")
            };
            let [Value::U8(a), Value::U8(b)] = tags.as_slice() else {
                panic!("unexpected tag array {tags:?}")
            };
            format!("s({tick},{reading},{a},{b})")
        }
        other => panic!("unexpected teaching value {other:?}"),
    }
}

fn teaching_typed(module: &SequenceModule, value: &TypedValue) -> String {
    teaching_value(module, value.shape, &value.value)
}

fn teaching_frame(module: &SequenceModule, site: ModuleSite) -> String {
    format!(
        "{}.{}",
        site.activation, module.functions[site.function].name
    )
}

fn teaching_arguments(
    module: &SequenceModule,
    caller: Option<ModuleSite>,
    args: &[ModuleArgument],
    owner_profile: bool,
    names: &TeachingNames,
    ids: &TeachingIds,
) -> String {
    let caller_label = caller
        .map(|site| teaching_frame(module, site))
        .unwrap_or_else(|| "-".into());
    let args = args
        .iter()
        .map(|arg| match arg {
            ModuleArgument::Copy(value) => {
                let encoded = teaching_typed(module, value);
                if owner_profile {
                    format!("copy({encoded})")
                } else {
                    encoded
                }
            }
            ModuleArgument::Take(owner) => {
                assert!(owner_profile);
                let caller = caller.expect("owner actual from a caller");
                format!(
                    "take({})",
                    teaching_snapshot(module, caller.activation, owner, names, ids)
                )
            }
            ModuleArgument::Share(_) | ModuleArgument::Mut(_) => {
                panic!("old teaching fixture received a loan")
            }
        })
        .collect::<Vec<_>>()
        .join(";");
    format!("{caller_label}:[{args}]")
}
fn teaching_optional(module: &SequenceModule, old: Option<&TypedValue>) -> String {
    old.map(|v| format!("some({})", teaching_typed(module, v)))
        .unwrap_or_else(|| "none".into())
}

type TeachingNames = BTreeMap<(usize, usize), String>;
type TeachingIds = BTreeMap<Identity, usize>;

fn teaching_snapshot(
    module: &SequenceModule,
    activation: usize,
    owner: &Snapshot,
    names: &TeachingNames,
    ids: &TeachingIds,
) -> String {
    let name = &names[&(activation, owner.local)];
    let id = ids[&owner.id];
    let label = teaching_shape(&module.shapes[owner.shape]);
    let items = owner
        .initialized
        .iter()
        .map(|value| teaching_value(module, owner.shape, value))
        .collect::<Vec<_>>()
        .join(";");
    format!("{name}@{id}:{label}:{}:[{items}]", owner.capacity)
}

fn teaching_bool(value: bool) -> String {
    format!("b{}", u8::from(value))
}

fn same_descriptor(left: &Snapshot, right: &Snapshot) {
    assert_eq!(
        (left.id, left.shape, left.capacity, &left.initialized),
        (right.id, right.shape, right.capacity, &right.initialized)
    );
}

fn entered_owner_name(function: &str, index: usize) -> &'static str {
    match (function, index) {
        ("relay" | "append" | "replace_fresh", 0) => "input",
        ("retain_right", 0) => "left",
        ("retain_right", 1) => "right",
        ("retire_empty", 0) => "peer",
        other => panic!("unexpected teaching take {other:?}"),
    }
}

fn returned_owner_name(caller: &str, callee: &str) -> &'static str {
    match (caller, callee) {
        ("main", "fresh_sample") => "seed",
        ("relay", "append") => "returned",
        ("main", "relay") => "filled",
        ("main", "replace_fresh") => "fresh",
        ("main", "retain_right") => "chosen",
        other => panic!("unexpected teaching owner resume {other:?}"),
    }
}

// Independently normalized oracle projection: include actual arguments,
// helper results and every live current/suspended owner snapshot. The
// transfer profile explicitly observes captured Take snapshots, pretransfer
// owner returns and owner Resume; ordinary copy Call/Resume bookkeeping
// and local Copy observations stay outside this projection.
fn teaching_trace(
    case: &str,
    module: &SequenceModule,
    report: &ModuleReport,
) -> (String, Vec<String>) {
    let owner_profile = matches!(case, "record_transfer" | "scalar_transfer");
    let mut names = TeachingNames::new();
    let mut ids = TeachingIds::new();
    let mut retired = BTreeSet::new();
    let mut frames = BTreeMap::new();
    let mut frontier = BTreeMap::new();
    let mut pending_owner_returns = BTreeMap::<usize, Snapshot>::new();
    let mut rows = Vec::new();
    let mut responses = String::new();
    let mut returned = None;
    for step in &report.steps {
        let activation = step.site.activation;
        let function = &module.functions[step.site.function].name;
        let frame = teaching_frame(module, step.site);
        let (op, owner, detail, result) = match &step.event {
            ModuleEvent::Enter { caller, arguments } => {
                assert!(frames.insert(activation, step.site.function).is_none());
                assert!(frontier.insert(activation, ids.len() + 1).is_none());
                let detail =
                    teaching_arguments(module, *caller, arguments, owner_profile, &names, &ids);
                let mut taken = 0;
                for (index, (param, arg)) in module.functions[step.site.function]
                    .params
                    .iter()
                    .zip(arguments)
                    .enumerate()
                {
                    let ModuleArgument::Take(old) = arg else {
                        continue;
                    };
                    assert!(owner_profile);
                    let caller = caller.expect("take caller");
                    let actual = step
                        .live
                        .iter()
                        .find(|s| {
                            s.activation == activation
                                && s.function == step.site.function
                                && s.owner.local == *param
                        })
                        .expect("taken owner in callee");
                    same_descriptor(old, &actual.owner);
                    assert!(step.live.iter().all(
                        |s| !(s.activation == caller.activation && s.owner.local == old.local)
                    ));
                    let name = format!("{frame}.{}", entered_owner_name(function, index));
                    assert!(names.insert((activation, *param), name).is_none());
                    taken += 1;
                }
                assert_eq!(
                    step.live
                        .iter()
                        .filter(|s| s.activation == activation)
                        .count(),
                    taken
                );
                ("enter", "-".into(), detail, "-".into())
            }
            ModuleEvent::Return {
                caller,
                arguments,
                value,
                relation_holds,
            } => {
                assert!(relation_holds);
                let detail =
                    teaching_arguments(module, *caller, arguments, owner_profile, &names, &ids);
                let value = match value {
                    ModuleResult::Owner(owner) => {
                        assert!(owner_profile);
                        let ir::ReturnRelation::Owner(relation) =
                            &module.functions[step.site.function].returns
                        else {
                            panic!("owner returned without its exact relation")
                        };
                        match relation.origin {
                            ir::OwnerOrigin::Fresh => {
                                assert!(ids[&owner.id] >= frontier[&activation])
                            }
                            ir::OwnerOrigin::TransferParam(param) => {
                                let index = module.functions[step.site.function]
                                    .params
                                    .iter()
                                    .position(|p| *p == param)
                                    .unwrap();
                                let ModuleArgument::Take(input) = &arguments[index] else {
                                    panic!("transfer origin not an owner")
                                };
                                assert_eq!((owner.id, owner.shape), (input.id, input.shape));
                            }
                        }
                        let live = step
                            .live
                            .iter()
                            .filter(|s| s.activation == activation)
                            .collect::<Vec<_>>();
                        assert_eq!(live.len(), 1);
                        assert_eq!(&live[0].owner, owner);
                        assert!(
                            pending_owner_returns
                                .insert(activation, owner.clone())
                                .is_none()
                        );
                        format!(
                            "owner({})",
                            teaching_snapshot(module, activation, owner, &names, &ids)
                        )
                    }
                    other => {
                        assert!(step.live.iter().all(|s| s.activation != activation));
                        copy_result(other)
                            .map(|v| teaching_typed(module, v))
                            .unwrap_or_else(|| "unit".into())
                    }
                };
                if activation == 0 {
                    assert!(returned.replace(value.clone()).is_none());
                }
                ("return", "-".into(), detail, value)
            }
            ModuleEvent::Resume {
                callee_activation,
                dest: ir::CallDest::Owner(dest),
                value: ModuleResult::Owner(owner),
            } => {
                assert!(owner_profile);
                let old = pending_owner_returns
                    .remove(callee_activation)
                    .expect("owner packet returned by callee");
                same_descriptor(&old, owner);
                assert_eq!(owner.local, *dest);
                let callee = &module.functions[frames[callee_activation]].name;
                let local = returned_owner_name(function, callee);
                let name = format!("{frame}.{local}");
                assert!(names.insert((activation, *dest), name.clone()).is_none());
                assert!(step.live.iter().all(|s| s.activation != *callee_activation));
                assert_eq!(
                    step.live.iter().filter(|s| s.owner.id == owner.id).count(),
                    1
                );
                let live = step
                    .live
                    .iter()
                    .find(|s| s.activation == activation && s.owner.local == *dest)
                    .unwrap();
                assert_eq!(&live.owner, owner);
                (
                    "resume",
                    name,
                    callee_activation.to_string(),
                    format!(
                        "owner({})",
                        teaching_snapshot(module, activation, owner, &names, &ids)
                    ),
                )
            }
            ModuleEvent::Operation(Event::Empty { owner }) => {
                let local = match (case, function.as_str(), ids.len()) {
                    ("record_transfer", "main", 0) => "peer",
                    ("record_transfer", "fresh_sample", 1) => "buffer",
                    ("scalar_transfer", "main", 0) => "marker",
                    ("scalar_transfer", "main", 1) => "older",
                    ("scalar_transfer", "replace_fresh", 2) => "replacement",
                    ("scalar_transfer", "main", 3) => "left",
                    (_, "main", _) if !owner_profile => "anchor",
                    (_, "save_sample", _) => "saved",
                    (_, "visit_empty" | "save_scalar", _) => "scratch",
                    other => panic!("unexpected teaching creation {other:?}"),
                };
                let name = format!("{frame}.{local}");
                assert!(names.insert((activation, *owner), name.clone()).is_none());
                let created = step
                    .live
                    .iter()
                    .find(|s| {
                        s.activation == activation
                            && s.function == step.site.function
                            && s.owner.local == *owner
                    })
                    .expect("created owner");
                let id = ids.len() + 1;
                assert!(ids.insert(created.owner.id, id).is_none());
                assert_eq!(created.owner.capacity, 0);
                assert!(created.owner.initialized.is_empty());
                (
                    "empty",
                    name,
                    teaching_shape(&module.shapes[created.owner.shape]).into(),
                    "-".into(),
                )
            }
            ModuleEvent::Operation(Event::Move { source, dest, id }) => {
                assert!(owner_profile);
                assert_eq!(function, "append");
                let name = format!("{frame}.buffer");
                assert!(names.insert((activation, *dest), name.clone()).is_none());
                let moved = step
                    .live
                    .iter()
                    .find(|s| s.activation == activation && s.owner.local == *dest)
                    .unwrap();
                assert_eq!(moved.owner.id, *id);
                assert!(
                    step.live
                        .iter()
                        .all(|s| !(s.activation == activation && s.owner.local == *source))
                );
                (
                    "move",
                    names[&(activation, *source)].clone(),
                    name,
                    ids[id].to_string(),
                )
            }
            ModuleEvent::Operation(Event::Reserve {
                owner,
                target,
                response,
                success,
            }) => {
                let answer = match response {
                    Some(R::Available) => "A",
                    Some(R::Denied) => "D",
                    None => "-",
                };
                if response.is_some() {
                    responses.push_str(answer);
                }
                (
                    "reserve",
                    names[&(activation, *owner)].clone(),
                    format!("{target},{answer}"),
                    teaching_bool(*success),
                )
            }
            ModuleEvent::Operation(Event::Push {
                owner,
                value,
                success,
            }) => (
                "push",
                names[&(activation, *owner)].clone(),
                teaching_typed(module, value),
                teaching_bool(*success),
            ),
            ModuleEvent::Operation(Event::TryPop { owner, dest, old }) => {
                assert_eq!(step.site.op, None);
                assert!(
                    matches!(module.functions[step.site.function].blocks[step.site.block].exit,
                    Exit::TryPop { owner: actual, dest: target, .. } if actual == *owner && target == *dest)
                );
                (
                    "pop",
                    names[&(activation, *owner)].clone(),
                    "-".into(),
                    teaching_optional(module, old.as_ref()),
                )
            }
            ModuleEvent::Operation(Event::Len { owner, length, .. }) => (
                "len",
                names[&(activation, *owner)].clone(),
                "-".into(),
                format!("u64({length})"),
            ),
            ModuleEvent::Operation(Event::Drop { retired: old }) => {
                assert!(retired.insert(ids[&old.id]));
                assert!(step.live.iter().all(|s| s.owner.id != old.id));
                (
                    "drop",
                    names[&(activation, old.local)].clone(),
                    "-".into(),
                    teaching_snapshot(module, activation, old, &names, &ids),
                )
            }
            ModuleEvent::Call { .. }
            | ModuleEvent::Resume { .. }
            | ModuleEvent::Operation(Event::Copy { .. }) => continue,
            other => panic!("unexpected teaching event {other:?}"),
        };
        let mut live = step
            .live
            .iter()
            .map(|s| {
                assert_eq!(
                    module.functions[s.function].locals[s.owner.local].kind,
                    LocalKind::Owner(s.owner.owner_type())
                );
                teaching_snapshot(module, s.activation, &s.owner, &names, &ids)
            })
            .collect::<Vec<_>>();
        live.sort();
        let live = if live.is_empty() {
            "-".into()
        } else {
            live.join(",")
        };
        rows.push(format!("E|{frame}|{op}|{owner}|{detail}|{result}|{live}"));
    }
    assert!(pending_owner_returns.is_empty());
    assert_eq!(retired, (1..=ids.len()).collect());
    assert_eq!(responses.len(), report.reserves_consumed);
    assert!(report.live.is_empty());
    let returned = returned.expect("root result");
    let retired = retired
        .iter()
        .map(|n| n.to_string())
        .collect::<Vec<_>>()
        .join(",");
    rows.insert(
        0,
        format!(
            "S|{case}|{responses}|{returned}|{}|{}|{}|{retired}|{}",
            report.reserves_consumed, report.peak_owners, report.peak_cells, report.peak_depth
        ),
    );
    (responses, rows)
}

fn compare_teaching_modules(trace: &str, cases: &[(&str, &str, usize)], counts: (usize, usize)) {
    let lines = trace.lines().collect::<Vec<_>>();
    let mut expected = BTreeMap::new();
    for group in lines.split(|line| *line == "X").filter(|g| !g.is_empty()) {
        let fields = group[0].split('|').collect::<Vec<_>>();
        assert_eq!(fields[0], "S");
        assert!(
            expected
                .insert((fields[1].to_owned(), fields[2].to_owned()), group)
                .is_none()
        );
    }
    let mut schedules = 0;
    let mut steps = 0;
    for &(case, source, count) in cases {
        let module = lower_teaching(source);
        let proof = verify_sequence_module(&module).unwrap_or_else(|e| panic!("{case}: {e:?}"));
        assert_eq!(proof.module(), &module);
        assert_eq!(proof.normal_paths(), count);
        let expected_returns = module.functions[module.entry]
            .returns
            .copy_alternatives()
            .unwrap()
            .iter()
            .map(|relation| {
                let ReturnAlternative::Literal(value) = relation else {
                    panic!("closed root literal")
                };
                Some(value.clone())
            })
            .collect::<Vec<_>>();
        assert_eq!(expected_returns.len(), proof.observed_returns().len());
        assert!(
            expected_returns
                .iter()
                .all(|v| proof.observed_returns().contains(v))
        );
        let reports = reference_leaves(&module);
        assert_eq!(reports.len(), count);
        let mut observations = proof.observations().to_vec();
        for report in reports {
            let actual_observation = project(&module, &report);
            let pos = observations
                .iter()
                .position(|o| o == &actual_observation)
                .expect("ordered module proof/reference row");
            observations.swap_remove(pos);
            assert!(report.peak_owners <= proof.bounds().peak_owners);
            assert!(report.peak_cells <= proof.bounds().peak_cells as u64);
            assert!(report.peak_locals <= proof.bounds().peak_locals);
            assert!(report.peak_depth <= proof.bounds().call_depth);
            let (schedule, actual) = teaching_trace(case, &module, &report);
            let oracle = expected
                .remove(&(case.to_owned(), schedule.clone()))
                .expect("independent oracle row");
            assert_eq!(actual, oracle, "{case} {schedule}");
            schedules += 1;
            steps += actual.len() - 1;
        }
        assert!(observations.is_empty());
    }
    assert!(expected.is_empty());
    assert_eq!((schedules, steps), counts);
}

#[test]
fn actual_copy_helper_teaching_modules_match_independent_finite_traces() {
    compare_teaching_modules(
        TEACHING_TRACE,
        &[
            ("record_replay", RECORD_TEACHING, 8),
            ("scalar_and_unit", SCALAR_TEACHING, 4),
        ],
        (12, 228),
    );
}

#[test]
fn actual_owner_transfer_teaching_modules_match_independent_finite_traces() {
    compare_teaching_modules(
        TRANSFER_TRACE,
        &[
            ("record_transfer", RECORD_TRANSFER, 4),
            ("scalar_transfer", SCALAR_TRANSFER, 4),
        ],
        (8, 176),
    );
}

#[test]
fn actual_teaching_helper_relation_refuses_wrong_reachable_return() {
    let original = RECORD_TEACHING.replace("\r\n", "\n");
    let old = "ensures {\n    result == value ||\n    result == new Sample<i16,const 2>{tick:0,reading:0,tags:[0,0]}\n}";
    assert_eq!(original.matches(old).count(), 2);
    // Change only save_sample; the unchanged root and replay relations
    // still permit the concrete fallback, but must never excuse the
    // actual helper's false captured-parameter-only claim.
    let bad = original.replacen(old, "ensures {result == value}", 1);
    let module = lower_teaching(&bad);
    let error = verify_sequence_module(&module).unwrap_err();
    let SequenceModuleProofError::UnexpectedReturn {
        site,
        callers,
        arguments,
        actual,
    } = error
    else {
        panic!("expected actual helper relation refusal: {error:?}")
    };
    assert_eq!(module.functions[site.function].name, "save_sample");
    assert_eq!(callers.len(), 2);
    assert_eq!(module.functions[callers[0].function].name, "main");
    assert_eq!(module.functions[callers[1].function].name, "replay_sample");
    assert!(
        module.functions[module.entry]
            .returns
            .copy_alternatives()
            .unwrap()
            .iter()
            .any(|r| matches!(r,ReturnAlternative::Literal(v) if Some(v) == actual.as_deref()))
    );
    assert_ne!(arguments.first(), actual.as_deref());

    // A concrete denied call fails the helper even though its suspended
    // caller owns a valid empty descriptor and its planned result is
    // permitted by the main relation.
    let report = run_module(&module, &[R::Denied, R::Denied], ir::MAX_WORK as u64).unwrap();
    let ModuleCompletion::Postcondition { site: stopped } = report.completion else {
        panic!("expected independent reference helper failure")
    };
    assert_eq!(module.functions[stopped.function].name, "save_sample");
    assert_eq!(stopped.activation, 2);
    let last = report.steps.last().unwrap();
    assert_eq!(last.site, stopped);
    let ModuleEvent::Return {
        arguments: args,
        value,
        relation_holds,
        ..
    } = &last.event
    else {
        panic!("missing actual return")
    };
    assert!(!relation_holds);
    assert_eq!(
        teaching_typed(&module, copy_argument(&args[0])),
        "s(7,-32768,1,255)"
    );
    assert_eq!(
        teaching_typed(&module, copy_result(value).unwrap()),
        "s(0,0,0,0)"
    );
    assert_eq!(report.live.len(), 1);
    assert_eq!(report.live[0].activation, 0);
    assert!(report.live[0].owner.initialized.is_empty());

    assert!(reference_leaves(&module).iter().any(|report| {
        let ModuleCompletion::Postcondition { site: stopped } = report.completion else {
            return false;
        };
        let Some(last) = report.steps.last() else {
            return false;
        };
        let ModuleEvent::Return {
            arguments: args,
            value,
            relation_holds,
            caller,
        } = &last.event
        else {
            return false;
        };
        !relation_holds
            && proof_site(stopped) == site
            && caller.map(proof_site) == Some(callers[1])
            && args
                .iter()
                .map(|arg| &copy_argument(arg).value)
                .eq(arguments.iter())
            && copy_result(value).map(|v| &v.value) == actual.as_deref()
    }));
}

#[test]
fn ordinary_teaching_module_type_effect_and_cleanup_errors_refuse_lowering() {
    let record = RECORD_TEACHING.replace("\r\n", "\n");
    let scalar = SCALAR_TEACHING.replace("\r\n", "\n");
    for (base, old, new) in [
        (
            record.as_str(),
            "fn replay_sample(value:Sample<i16,const 2>) -> Sample<i16,const 2> effects [Alloc]",
            "fn replay_sample(value:Sample<i16,const 2>) -> Sample<i16,const 2> effects []",
        ),
        (
            scalar.as_str(),
            "let input:i16 = -32768;",
            "let input:u16 = 65535;",
        ),
        (
            scalar.as_str(),
            "if ready {} else { vec_drop(scratch); return -1; }",
            "if ready {} else { return -1; }",
        ),
    ] {
        assert_eq!(base.matches(old).count(), 1);
        let changed = base.replace(old, new);
        let ast = rable_syntax::parse(&changed).expect("ordinary negative syntax");
        assert!(
            ir::lower_module(&ast).is_err(),
            "unexpected ordinary module admission: {new}"
        );
    }
}

#[test]
fn actual_teaching_owner_contract_refuses_wrong_complete_prefix() {
    // The returned identity really is fresh, but the stated prefix is
    // false on available growth. Main could otherwise still return its
    // permitted value; the helper relation must be checked first.
    let original = RECORD_TRANSFER.replace("\r\n", "\n");
    let old = "proof_cap(result)==2 && proof_prefix(result)==[item]";
    assert_eq!(original.matches(old).count(), 1);
    let changed = original.replace(old, "proof_cap(result)==2 && proof_prefix(result)==[]");
    let module = lower_teaching(&changed);
    let error = verify_sequence_module(&module).unwrap_err();
    let SequenceModuleProofError::UnexpectedOwnerReturn {
        site,
        callers,
        arguments,
        actual,
    } = error
    else {
        panic!("expected actual owner relation refusal: {error:?}")
    };
    assert_eq!(module.functions[site.function].name, "fresh_sample");
    assert_eq!(callers.len(), 1);
    assert_eq!(module.functions[callers[0].function].name, "main");
    let SequenceModuleResult::Owner(actual_owner) = actual.as_ref() else {
        panic!("owner tuple required")
    };
    assert_eq!(actual_owner.capacity, 2);
    let [SequenceModuleArgument::Copy { shape, value }] = arguments.as_slice() else {
        panic!("captured record")
    };
    assert_eq!(*shape, actual_owner.shape);
    assert_eq!(actual_owner.prefix.as_slice(), std::slice::from_ref(value));

    let report = run_module(&module, &[R::Denied, R::Available], ir::MAX_WORK as u64).unwrap();
    let ModuleCompletion::Postcondition { site: stopped } = report.completion else {
        panic!("owner return relation must fail")
    };
    assert_eq!(module.functions[stopped.function].name, "fresh_sample");
    assert_eq!(stopped.activation, 1);
    let last = report.steps.last().unwrap();
    assert_eq!(last.site, stopped);
    let ModuleEvent::Return {
        arguments: args,
        value: ModuleResult::Owner(owner),
        relation_holds,
        ..
    } = &last.event
    else {
        panic!("actual owner return")
    };
    assert!(!relation_holds);
    assert_eq!(owner.capacity, 2);
    assert_eq!(owner.initialized.len(), 1);
    assert_eq!(
        teaching_value(&module, owner.shape, &owner.initialized[0]),
        "s(7,-32768,1,255)"
    );
    assert_eq!(
        teaching_typed(&module, copy_argument(&args[0])),
        "s(7,-32768,1,255)"
    );
    assert_eq!(report.live.len(), 2);
    assert!(
        report
            .live
            .iter()
            .any(|s| s.activation == 0 && s.owner.capacity == 0 && s.owner.initialized.is_empty())
    );
    assert!(
        report
            .live
            .iter()
            .any(|s| s.activation == stopped.activation && s.owner == *owner)
    );

    assert!(reference_leaves(&module).iter().any(|report| {
        let ModuleCompletion::Postcondition { site: stopped } = report.completion else {
            return false;
        };
        let Some(last) = report.steps.last() else {
            return false;
        };
        let ModuleEvent::Return {
            arguments: args,
            value,
            relation_holds,
            caller,
        } = &last.event
        else {
            return false;
        };
        !relation_holds
            && proof_site(stopped) == site
            && caller.map(proof_site) == Some(callers[0])
            && args.iter().map(argument).eq(arguments.iter().cloned())
            && outcome(value) == *actual
    }));
}

#[test]
fn ordinary_teaching_owner_source_errors_refuse_lowering() {
    let record = RECORD_TRANSFER.replace("\r\n", "\n");
    let scalar = SCALAR_TRANSFER.replace("\r\n", "\n");
    for (base, old, new) in [
        (
            record.as_str(),
            "let peer_count:u64 = vec_len(&peer);",
            "let peer_count:u64 = vec_len(&seed);",
        ),
        (
            scalar.as_str(),
            "retain_right(left,fresh)",
            "retain_right(fresh,fresh)",
        ),
        (
            scalar.as_str(),
            "    vec_drop(left);\n    return right;",
            "    return right;",
        ),
        (
            record.as_str(),
            "let returned:Vec<Sample<i16,const 2>> = append(input,item);",
            "vec_drop(input);\n    let returned:Vec<Sample<i16,const 2>> = fresh_sample(item);",
        ),
    ] {
        assert_eq!(base.matches(old).count(), 1);
        let changed = base.replace(old, new);
        let ast = rable_syntax::parse(&changed).expect("ordinary owner negative syntax");
        assert!(
            ir::lower_module(&ast).is_err(),
            "unexpected owner module admission: {new}"
        );
    }
}
