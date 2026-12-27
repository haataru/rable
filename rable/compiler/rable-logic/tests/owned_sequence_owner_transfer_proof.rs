use rable_logic::{
    SequenceGrowthOutcome, SequenceModuleArgument, SequenceModuleEvent, SequenceModuleObservation,
    SequenceModuleProofError, SequenceModuleResult, SequenceModuleSite, SequenceOwnerSnapshot,
    SequenceSite, VerifiedSequenceModule, verify_sequence_module,
};
use rable_mir::Ty;
use rable_mir::owned_sequence::{
    self as ir, Block, CallArg, CallDest, CapacityTerm, CopyTerm, Effect, Exit, FunctionResult,
    LocalDecl, LocalKind, Op, Operand, OwnerOrigin, OwnerRelation, OwnerState, PrefixTerm,
    ReturnAlternative, ReturnRelation, SequenceFunction, SequenceModule, Value,
};

use rable_semantics::owned_sequence_reference::{
    Event, Incomplete, ModuleArgument, ModuleCompletion, ModuleEvent, ModuleResult, ModuleSite,
    Snapshot, run_module,
};
use rable_semantics::resource_reference::ReserveResponse as R;

fn proof_location(s: ModuleSite) -> SequenceModuleSite {
    SequenceModuleSite {
        function: s.function,
        activation: s.activation,
        site: SequenceSite {
            block: s.block,
            op: s.op,
        },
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
fn argument(a: &ModuleArgument) -> SequenceModuleArgument {
    match a {
        ModuleArgument::Copy(v) => SequenceModuleArgument::Copy {
            shape: v.shape,
            value: v.value.clone(),
        },
        ModuleArgument::Take(s) => SequenceModuleArgument::Take(snapshot(s)),
        ModuleArgument::Share(_) | ModuleArgument::Mut(_) => {
            panic!("old transfer fixture received a loan")
        }
    }
}
fn outcome(v: &ModuleResult) -> SequenceModuleResult {
    match v {
        ModuleResult::Unit => SequenceModuleResult::Unit,
        ModuleResult::Copy(v) => SequenceModuleResult::Copy {
            shape: v.shape,
            value: v.value.clone(),
        },
        ModuleResult::Owner(s) => SequenceModuleResult::Owner(snapshot(s)),
    }
}

fn compare_independent_paths(module: &SequenceModule, proof: &VerifiedSequenceModule) {
    // Discover the abstract response tree independently of proof rows.
    let mut pending = vec![vec![]];
    let mut expected = Vec::new();
    while let Some(schedule) = pending.pop() {
        let report = run_module(module, &schedule, ir::MAX_WORK as u64).unwrap();
        assert_eq!(report.reserves_consumed, schedule.len());
        let return_value = match report.completion {
            ModuleCompletion::Incomplete(Incomplete::MissingReserveResponse) => {
                assert!(schedule.len() < 4);
                for choice in [R::Available, R::Denied] {
                    let mut next = schedule.clone();
                    next.push(choice);
                    pending.push(next);
                }
                continue;
            }
            ModuleCompletion::Returned(value) => value,
            other => panic!("incomplete/faulty owner reference path: {other:?}"),
        };
        assert!(report.live.is_empty());
        assert!(report.peak_owners <= proof.bounds().peak_owners);
        assert!(report.peak_cells <= proof.bounds().peak_cells as u64);
        let mut events = Vec::new();
        for step in &report.steps {
            match &step.event {
                ModuleEvent::Call {
                    callee,
                    callee_activation,
                    arguments,
                    dest,
                } if matches!(module.functions[*callee].result, FunctionResult::Owner(_))
                    || arguments
                        .iter()
                        .any(|a| matches!(a, ModuleArgument::Take(_))) =>
                {
                    events.push(SequenceModuleEvent::OwnerCall {
                        site: proof_location(step.site),
                        callee: *callee,
                        callee_activation: *callee_activation,
                        arguments: arguments.iter().map(argument).collect(),
                        dest: *dest,
                    });
                }
                ModuleEvent::Operation(Event::Reserve {
                    response: Some(r), ..
                }) => {
                    events.push(SequenceModuleEvent::Growth {
                        site: proof_location(step.site),
                        outcome: match r {
                            R::Available => SequenceGrowthOutcome::Available,
                            R::Denied => SequenceGrowthOutcome::Denied,
                        },
                    });
                }
                ModuleEvent::Return {
                    caller,
                    arguments,
                    value,
                    relation_holds,
                } => {
                    assert!(relation_holds);
                    events.push(SequenceModuleEvent::Return {
                        site: proof_location(step.site),
                        caller: caller.map(proof_location),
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
                    panic!("old transfer fixture received a loan event")
                }
                _ => {}
            }
        }
        expected.push(SequenceModuleObservation {
            events,
            return_value,
        });
    }
    assert_eq!(expected.len(), proof.normal_paths());
    for row in proof.observations() {
        let pos = expected
            .iter()
            .position(|observed| observed == row)
            .expect("exact owner transfer trace match");
        expected.swap_remove(pos);
    }
    assert!(expected.is_empty());
}

fn own(shape: usize, mutable: bool) -> LocalDecl {
    LocalDecl {
        kind: LocalKind::Owner(ir::OwnerType::vector(shape)),
        mutable,
    }
}
fn copy(shape: usize, mutable: bool) -> LocalDecl {
    LocalDecl {
        kind: LocalKind::Value(shape),
        mutable,
    }
}
fn local(id: usize) -> Operand {
    Operand::Local(id)
}
fn lit(shape: usize, value: Value) -> Operand {
    Operand::Literal { shape, value }
}
fn n(value: u64) -> Operand {
    lit(1, Value::U64(value))
}
fn block(ops: Vec<Op>, exit: Exit) -> Block {
    Block { ops, exit }
}
fn call(callee: usize, args: Vec<CallArg>, dest: CallDest) -> Op {
    Op::Call { callee, args, dest }
}
fn take(id: usize) -> CallArg {
    CallArg::Take(id)
}
fn arg(id: usize) -> CallArg {
    CallArg::Copy(local(id))
}
fn drop(owner: usize) -> Op {
    Op::Drop { owner }
}
fn push(owner: usize, value: Operand, success: usize) -> Op {
    Op::Push {
        owner,
        value,
        success,
    }
}
fn branch(condition: usize, yes: usize, no: usize) -> Exit {
    Exit::Branch {
        condition: local(condition),
        then_block: yes,
        else_block: no,
    }
}
fn owner_relation(origin: OwnerOrigin, states: Vec<OwnerState>) -> ReturnRelation {
    ReturnRelation::Owner(OwnerRelation { origin, states })
}
fn old_state(param: usize) -> OwnerState {
    OwnerState {
        capacity: CapacityTerm::OldCapacity(param),
        prefix: PrefixTerm::OldPrefix(param),
    }
}
fn append_state(param: usize, item: usize) -> OwnerState {
    OwnerState {
        capacity: CapacityTerm::OldCapacity(param),
        prefix: PrefixTerm::Append {
            owner_param: param,
            value: CopyTerm::Param(item),
        },
    }
}
fn new_state(capacity: u64, prefix: Vec<CopyTerm>) -> OwnerState {
    OwnerState {
        capacity: CapacityTerm::Literal(capacity),
        prefix: PrefixTerm::Literal(prefix),
    }
}

fn transfer_module(ty: Ty, x: Value, y: Value, fallback: Value) -> SequenceModule {
    SequenceModule {
        shapes: vec![ty, Ty::U64, Ty::Bool, Ty::U8],
        entry: 0,
        functions: vec![
            SequenceFunction {
                name: "main".into(),
                params: vec![],
                entry: 0,
                locals: vec![
                    own(2, false),
                    own(3, false),
                    own(0, false),
                    own(0, false),
                    own(0, true),
                    copy(0, false),
                ],
                blocks: vec![
                    block(
                        vec![
                            Op::Empty { owner: 0 },
                            Op::Empty { owner: 1 },
                            Op::Empty { owner: 2 },
                            call(1, vec![CallArg::Copy(lit(0, x))], CallDest::Owner(3)),
                            call(
                                3,
                                vec![take(3), CallArg::Copy(lit(0, y.clone()))],
                                CallDest::Owner(4),
                            ),
                        ],
                        Exit::TryPop {
                            owner: 4,
                            dest: 5,
                            some_block: 1,
                            none_block: 2,
                        },
                    ),
                    block(
                        vec![drop(4), drop(0), drop(1), drop(2)],
                        Exit::Return(Some(local(5))),
                    ),
                    block(
                        vec![drop(4), drop(0), drop(1), drop(2)],
                        Exit::Return(Some(lit(0, fallback.clone()))),
                    ),
                ],
                result: FunctionResult::Copy(0),
                effects: vec![Effect::Alloc],
                returns: ReturnRelation::Copy(vec![
                    ReturnAlternative::Literal(y),
                    ReturnAlternative::Literal(fallback),
                ]),
            },
            SequenceFunction {
                name: "make".into(),
                params: vec![0],
                entry: 0,
                locals: vec![copy(0, false), own(0, true), copy(2, true)],
                blocks: vec![
                    block(
                        vec![
                            Op::Empty { owner: 1 },
                            Op::ReserveTo {
                                owner: 1,
                                target: n(2),
                                success: 2,
                            },
                        ],
                        branch(2, 1, 2),
                    ),
                    block(vec![push(1, local(0), 2)], Exit::ReturnOwner(1)),
                    block(vec![], Exit::ReturnOwner(1)),
                ],
                result: FunctionResult::Owner(ir::OwnerType::vector(0)),
                effects: vec![Effect::Alloc],
                returns: owner_relation(
                    OwnerOrigin::Fresh,
                    vec![new_state(0, vec![]), new_state(2, vec![CopyTerm::Param(0)])],
                ),
            },
            SequenceFunction {
                name: "append".into(),
                params: vec![0, 1],
                entry: 0,
                locals: vec![own(0, false), copy(0, false), own(0, true), copy(2, false)],
                blocks: vec![block(
                    vec![Op::Move { source: 0, dest: 2 }, push(2, local(1), 3)],
                    Exit::ReturnOwner(2),
                )],
                result: FunctionResult::Owner(ir::OwnerType::vector(0)),
                effects: vec![Effect::Alloc],
                returns: owner_relation(
                    OwnerOrigin::TransferParam(0),
                    vec![old_state(0), append_state(0, 1)],
                ),
            },
            SequenceFunction {
                name: "twice".into(),
                params: vec![0, 1],
                entry: 0,
                locals: vec![own(0, false), copy(0, false), own(0, false), own(0, false)],
                blocks: vec![block(
                    vec![
                        call(2, vec![take(0), arg(1)], CallDest::Owner(2)),
                        call(2, vec![take(2), arg(1)], CallDest::Owner(3)),
                    ],
                    Exit::ReturnOwner(3),
                )],
                // For this closed caller only, at most one append can
                // succeed. No universal function theorem is implied.
                result: FunctionResult::Owner(ir::OwnerType::vector(0)),
                effects: vec![Effect::Alloc],
                returns: owner_relation(
                    OwnerOrigin::TransferParam(0),
                    vec![old_state(0), append_state(0, 1)],
                ),
            },
        ],
    }
}

fn record(a: i16, bytes: [u8; 2]) -> Value {
    Value::Record {
        name: "Element".into(),
        fields: vec![
            Value::I16(a),
            Value::Array(bytes.into_iter().map(Value::U8).collect()),
        ],
    }
}
fn record_ty() -> Ty {
    Ty::Record {
        name: "Element".into(),
        fields: vec![
            ("a".into(), Ty::I16),
            ("bytes".into(), Ty::Array(Box::new(Ty::U8), 2)),
        ],
    }
}

#[test]
fn fresh_and_nested_transfer_have_exact_snapshots_under_four_owner_peak() {
    let x = record(i16::MIN, [0, 1]);
    let y = record(i16::MAX, [254, 255]);
    let fallback = record(0, [0, 0]);
    let m = transfer_module(record_ty(), x.clone(), y.clone(), fallback.clone());
    let proof = verify_sequence_module(&m).unwrap();
    assert_eq!(proof.module(), &m);
    assert_eq!(proof.bounds().peak_owners, 4);
    assert_eq!(proof.bounds().peak_cells, 64 + 64 + 63 + 63);
    assert_eq!(proof.normal_paths(), 2);
    compare_independent_paths(&m, &proof);
    for row in proof.observations() {
        let available = row
            .events
            .iter()
            .find_map(|e| match e {
                SequenceModuleEvent::Growth { outcome, .. } => {
                    Some(*outcome == SequenceGrowthOutcome::Available)
                }
                _ => None,
            })
            .unwrap();
        let initial = if available { vec![x.clone()] } else { vec![] };
        let updated = if available {
            vec![x.clone(), y.clone()]
        } else {
            vec![]
        };
        let capacity = if available { 2 } else { 0 };
        let mut calls = Vec::new();
        let mut returns = Vec::new();
        for e in &row.events {
            match e {
                SequenceModuleEvent::OwnerCall {
                    site,
                    callee,
                    callee_activation,
                    arguments,
                    ..
                } => {
                    calls.push((*callee, *callee_activation));
                    if *callee != 1 {
                        let SequenceModuleArgument::Take(snapshot) = &arguments[0] else {
                            panic!("missing transfer")
                        };
                        assert_eq!(
                            (snapshot.identity, snapshot.shape, snapshot.capacity),
                            (3, 0, capacity)
                        );
                        let expected = if *callee_activation == 4 {
                            &updated
                        } else {
                            &initial
                        };
                        assert_eq!(&snapshot.prefix, expected);
                        assert_eq!(site.function, if *callee == 3 { 0 } else { 3 });
                    }
                }
                SequenceModuleEvent::Return {
                    site,
                    return_value: SequenceModuleResult::Owner(snapshot),
                    arguments,
                    ..
                } => {
                    returns.push((site.function, site.activation));
                    assert_eq!(
                        (snapshot.identity, snapshot.shape, snapshot.capacity),
                        (3, 0, capacity)
                    );
                    assert_eq!(
                        &snapshot.prefix,
                        if site.function == 1 {
                            &initial
                        } else {
                            &updated
                        }
                    );
                    if site.function != 1 {
                        let SequenceModuleArgument::Take(old) = &arguments[0] else {
                            panic!("missing entry snapshot")
                        };
                        assert_eq!(old.identity, snapshot.identity);
                        assert_eq!(
                            &old.prefix,
                            if site.activation == 4 {
                                &updated
                            } else {
                                &initial
                            }
                        );
                    }
                }
                SequenceModuleEvent::LoanStart { .. }
                | SequenceModuleEvent::LoanEnd { .. }
                | SequenceModuleEvent::TextConversion { .. } => {
                    panic!("old transfer fixture received a loan event")
                }
                _ => {}
            }
        }
        assert_eq!(calls, [(1, 1), (3, 2), (2, 3), (2, 4)]);
        assert_eq!(returns, [(1, 1), (2, 3), (2, 4), (3, 2)]);
        assert_eq!(
            row.return_value,
            Some(if available {
                y.clone()
            } else {
                fallback.clone()
            })
        );
    }
}

#[test]
fn correct_identity_does_not_hide_wrong_complete_old_prefix_contract() {
    let x = record(7, [1, 2]);
    let y = record(8, [3, 4]);
    let mut m = transfer_module(record_ty(), x.clone(), y.clone(), record(0, [0, 0]));
    m.functions[2].returns = owner_relation(OwnerOrigin::TransferParam(0), vec![old_state(0)]);
    let Err(SequenceModuleProofError::UnexpectedOwnerReturn {
        site,
        callers,
        arguments,
        actual,
    }) = verify_sequence_module(&m)
    else {
        panic!("expected wrong complete old-prefix relation")
    };
    assert_eq!((site.function, site.activation), (2, 3));
    assert_eq!(callers.len(), 2);
    let report = run_module(&m, &[R::Available], ir::MAX_WORK as u64).unwrap();
    let ModuleCompletion::Postcondition { site: stopped } = report.completion else {
        panic!("independent reference accepted a wrong old-prefix relation")
    };
    assert_eq!(proof_location(stopped), site);
    let ModuleEvent::Return {
        caller,
        arguments: captured,
        value,
        relation_holds,
    } = &report.steps.last().unwrap().event
    else {
        panic!("missing independently observed failed owner return")
    };
    assert_eq!(caller.map(proof_location), Some(callers[1]));
    assert!(!relation_holds);
    assert_eq!(captured.iter().map(argument).collect::<Vec<_>>(), arguments);
    assert_eq!(&outcome(value), actual.as_ref());
    let SequenceModuleArgument::Take(old) = &arguments[0] else {
        panic!("missing old")
    };
    let SequenceModuleResult::Owner(actual) = actual.as_ref() else {
        panic!("missing actual owner")
    };
    assert_eq!(old.identity, actual.identity);
    assert_eq!(old.capacity, actual.capacity);
    assert_eq!(old.prefix.as_slice(), std::slice::from_ref(&x));
    assert_eq!(actual.prefix, [x, y]);
}

#[test]
fn zero_width_elements_still_have_distinct_prefix_positions_through_transfer() {
    let empty = Value::Array(vec![]);
    let m = transfer_module(
        Ty::Array(Box::new(Ty::U8), 0),
        empty.clone(),
        empty.clone(),
        empty,
    );
    let proof = verify_sequence_module(&m).unwrap();
    assert_eq!(proof.normal_paths(), 2);
    compare_independent_paths(&m, &proof);
    assert!(proof.observations().iter().any(|row|row.events.iter().any(|e|matches!(
        e, SequenceModuleEvent::Return {return_value:SequenceModuleResult::Owner(s),..} if s.prefix.len()==2
    ))));
}

#[test]
fn multiple_take_consumes_one_owner_and_returns_the_other_identity() {
    let m = SequenceModule {
        shapes: vec![Ty::U8],
        entry: 0,
        functions: vec![
            SequenceFunction {
                name: "main".into(),
                params: vec![],
                locals: vec![own(0, false), own(0, false), own(0, false), own(0, false)],
                entry: 0,
                blocks: vec![block(
                    vec![
                        Op::Empty { owner: 0 },
                        Op::Empty { owner: 1 },
                        Op::Empty { owner: 2 },
                        call(1, vec![take(0), take(1)], CallDest::Owner(3)),
                        call(2, vec![take(3)], CallDest::Unit),
                        drop(2),
                    ],
                    Exit::Return(None),
                )],
                result: FunctionResult::Unit,
                effects: vec![Effect::Alloc],
                returns: ReturnRelation::Unit,
            },
            SequenceFunction {
                name: "select".into(),
                params: vec![0, 1],
                locals: vec![own(0, false), own(0, false)],
                entry: 0,
                blocks: vec![block(vec![drop(0)], Exit::ReturnOwner(1))],
                result: FunctionResult::Owner(ir::OwnerType::vector(0)),
                effects: vec![Effect::Alloc],
                returns: owner_relation(OwnerOrigin::TransferParam(1), vec![old_state(1)]),
            },
            SequenceFunction {
                name: "consume".into(),
                params: vec![0],
                locals: vec![own(0, false)],
                entry: 0,
                blocks: vec![block(vec![drop(0)], Exit::Return(None))],
                result: FunctionResult::Unit,
                effects: vec![Effect::Alloc],
                returns: ReturnRelation::Unit,
            },
        ],
    };
    ir::check_module(&m).unwrap();
    let proof = verify_sequence_module(&m).unwrap();
    assert_eq!(proof.normal_paths(), 1);
    compare_independent_paths(&m, &proof);
    assert_eq!(proof.bounds().peak_owners, 3);
    let events = &proof.observations()[0].events;
    assert!(
        matches!(&events[0], SequenceModuleEvent::OwnerCall {arguments,..}
        if matches!(&arguments[..],[SequenceModuleArgument::Take(a),SequenceModuleArgument::Take(b)] if a.identity==0 && b.identity==1))
    );
    assert!(
        matches!(&events[1], SequenceModuleEvent::Return {return_value:SequenceModuleResult::Owner(s),..} if s.identity==1)
    );
    assert!(
        matches!(&events[2], SequenceModuleEvent::OwnerCall {arguments,..}
        if matches!(&arguments[..],[SequenceModuleArgument::Take(a)] if a.identity==1))
    );
    assert!(matches!(
        &events[3],
        SequenceModuleEvent::Return {
            return_value: SequenceModuleResult::Unit,
            ..
        }
    ));
}

// Source-level witnesses for the common typed multi-frame refinement. The
// native one-frame profile is deliberately not changed by these tests.
const SAMPLE_TRANSFER: &str = include_str!("fixtures/typed_sample_take_return.rb");
const SAMPLE_FACTORY: &str = include_str!("fixtures/typed_sample_fresh_take_return.rb");

fn lower_sample(source: &str) -> SequenceModule {
    ir::lower_module(&rable_syntax::parse(source).unwrap()).unwrap()
}

fn sample_shape_and_value(module: &SequenceModule) -> (usize, Value) {
    let shape = module
        .shapes
        .iter()
        .position(|ty| matches!(ty, Ty::Record { name, .. } if name == "Sample"))
        .unwrap();
    assert_eq!(
        module.shapes[shape],
        Ty::Record {
            name: "Sample".into(),
            fields: vec![
                ("valid".into(), Ty::Bool),
                ("reading".into(), Ty::I16),
                ("code".into(), Ty::U8),
            ],
        }
    );
    // Independent literal oracle: packed bytes will be [1,0,128,173].
    (
        shape,
        Value::Record {
            name: "Sample".into(),
            fields: vec![Value::Bool(true), Value::I16(i16::MIN), Value::U8(173)],
        },
    )
}

fn assert_sample_snapshot(
    s: &Snapshot,
    identity: u64,
    shape: usize,
    capacity: u64,
    initialized: &[Value],
) {
    assert_eq!(s.id.generation(), identity);
    assert_eq!(s.shape, shape);
    assert_eq!(s.capacity, capacity);
    assert_eq!(s.initialized, initialized);
}

fn assert_live_sample(
    step: &rable_semantics::owned_sequence_reference::ModuleStep,
    activation: usize,
    function: usize,
    expected: &Snapshot,
) {
    let same: Vec<_> = step
        .live
        .iter()
        .filter(|s| s.owner.id == expected.id)
        .collect();
    assert_eq!(same.len(), 1, "{step:?}");
    assert_eq!(
        (same[0].activation, same[0].function),
        (activation, function)
    );
    assert_eq!(&same[0].owner, expected);
}

fn check_sample_histories(module: &SequenceModule, proof: &VerifiedSequenceModule, factory: bool) {
    assert_eq!(proof.module(), module);
    assert_eq!(proof.normal_paths(), 3);
    compare_independent_paths(module, proof);
    let (shape, sample) = sample_shape_and_value(module);
    let prefix = std::slice::from_ref(&sample);
    let id = u64::from(factory);
    let expand = module
        .functions
        .iter()
        .position(|f| f.name == "expand")
        .unwrap();
    let main = module.entry;
    let f = &module.functions[expand];
    let ReturnRelation::Owner(relation) = &f.returns else {
        panic!("missing exact owner result");
    };
    assert_eq!(
        f.locals[f.params[0]].kind,
        LocalKind::Owner(ir::OwnerType::vector(shape))
    );
    assert_eq!(
        f.result,
        FunctionResult::Owner(ir::OwnerType::vector(shape))
    );
    assert_eq!(relation.origin, OwnerOrigin::TransferParam(f.params[0]));
    assert_eq!(
        relation.states,
        [
            OwnerState {
                capacity: CapacityTerm::OldCapacity(f.params[0]),
                prefix: PrefixTerm::OldPrefix(f.params[0])
            },
            OwnerState {
                capacity: CapacityTerm::Literal(2),
                prefix: PrefixTerm::OldPrefix(f.params[0])
            },
        ]
    );

    // Full binary histories, including unused suffix on first denial.
    // The two positive first-capacity cases have equal source exits, but
    // different actual returned capacities: exit-only checks are insufficient.
    for first in [R::Denied, R::Available] {
        for second in [R::Denied, R::Available] {
            let schedule = [first, second];
            let report = run_module(module, &schedule, ir::MAX_WORK as u64).unwrap();
            let successful_first = first == R::Available;
            let cap = u64::from(second == R::Available) + 1;
            assert_eq!(
                report.completion,
                ModuleCompletion::Returned(Some(Value::U8(if successful_first {
                    173
                } else {
                    17
                })))
            );
            assert_eq!(
                report.reserves_consumed,
                if successful_first { 2 } else { 1 }
            );
            assert!(report.live.is_empty());
            assert_eq!(report.peak_owners, if factory { 2 } else { 1 });

            // The unrelated peer (factory fixture only) is owned by the
            // root even while it is suspended across the real helper call.
            for step in &report.steps {
                let mut unique = std::collections::BTreeSet::new();
                for live in &step.live {
                    assert!(unique.insert(live.owner.id.generation()));
                    if factory && live.owner.id.generation() == 0 {
                        assert_eq!((live.activation, live.function), (0, main));
                        assert_sample_snapshot(&live.owner, 0, shape, 0, &[]);
                    }
                }
            }

            let growth: Vec<_> = report
                .steps
                .iter()
                .filter_map(|s| match &s.event {
                    ModuleEvent::Operation(Event::Reserve {
                        target,
                        response,
                        success,
                        ..
                    }) => Some((s.site.function, *target, *response, *success)),
                    _ => None,
                })
                .collect();
            let mut expected = vec![(main, 1, Some(first), successful_first)];
            if successful_first {
                expected.push((expand, 2, Some(second), second == R::Available));
            }
            assert_eq!(growth, expected);

            if factory {
                let factory_function = module
                    .functions
                    .iter()
                    .position(|f| f.name == "make_samples")
                    .unwrap();
                let ReturnRelation::Owner(relation) = &module.functions[factory_function].returns
                else {
                    panic!("factory result")
                };
                assert_eq!(relation.origin, OwnerOrigin::Fresh);
                let call = report.steps.iter().position(|s| matches!(&s.event, ModuleEvent::Call { callee, .. } if *callee == factory_function)).unwrap();
                let ModuleEvent::Call {
                    callee_activation,
                    arguments,
                    dest,
                    ..
                } = &report.steps[call].event
                else {
                    unreachable!()
                };
                assert!(arguments.is_empty());
                assert_eq!(*callee_activation, 1);
                assert_eq!(report.steps[call].live.len(), 1);
                assert_eq!(report.steps[call].live[0].owner.id.generation(), 0);
                assert!(
                    matches!(&report.steps[call+1].event, ModuleEvent::Enter { arguments, .. } if arguments.is_empty())
                );
                assert_eq!(report.steps[call + 1].live.len(), 1);
                let ret = report.steps.iter().position(|s| matches!(&s.event, ModuleEvent::Return { value: ModuleResult::Owner(_), .. } if s.site.function == factory_function)).unwrap();
                let ModuleEvent::Return {
                    value: ModuleResult::Owner(fresh),
                    relation_holds: true,
                    ..
                } = &report.steps[ret].event
                else {
                    panic!("fresh return")
                };
                assert_sample_snapshot(fresh, 1, shape, 0, &[]);
                assert_live_sample(&report.steps[ret], 1, factory_function, fresh);
                let ModuleEvent::Resume {
                    callee_activation: 1,
                    dest: resumed,
                    value: ModuleResult::Owner(accepted),
                } = &report.steps[ret + 1].event
                else {
                    panic!("fresh acceptance")
                };
                assert_eq!(resumed, dest);
                assert_sample_snapshot(accepted, 1, shape, 0, &[]);
                assert_live_sample(&report.steps[ret + 1], 0, main, accepted);
                assert_eq!(report.steps[ret + 1].live.len(), 2);
            }

            let call = report.steps.iter().position(
                |s| matches!(&s.event, ModuleEvent::Call { callee, .. } if *callee == expand),
            );
            if successful_first {
                let call = call.expect("expand is called only after initialized push");
                let ModuleEvent::Call {
                    callee_activation,
                    arguments,
                    dest,
                    ..
                } = &report.steps[call].event
                else {
                    unreachable!()
                };
                let activation = *callee_activation;
                assert_eq!(activation, if factory { 2 } else { 1 });
                let [ModuleArgument::Take(old)] = arguments.as_slice() else {
                    panic!("missing Take")
                };
                assert_sample_snapshot(old, id, shape, 1, prefix);
                assert_live_sample(&report.steps[call], 0, main, old);
                let ModuleEvent::Enter {
                    arguments: entered,
                    caller: Some(caller),
                } = &report.steps[call + 1].event
                else {
                    panic!("missing callee entry")
                };
                assert_eq!(entered, arguments);
                assert_eq!(*caller, report.steps[call].site);
                let formal = report.steps[call + 1]
                    .live
                    .iter()
                    .find(|s| s.owner.id == old.id)
                    .unwrap();
                assert_eq!(formal.owner.local, f.params[0]);
                assert_sample_snapshot(&formal.owner, id, shape, 1, prefix);
                assert_live_sample(&report.steps[call + 1], activation, expand, &formal.owner);
                let ret = report.steps.iter().position(|s| matches!(&s.event, ModuleEvent::Return { value: ModuleResult::Owner(_), .. } if s.site.activation == activation)).unwrap();
                let ModuleEvent::Return {
                    arguments: captured,
                    value: ModuleResult::Owner(returned),
                    relation_holds: true,
                    ..
                } = &report.steps[ret].event
                else {
                    panic!("returned owner")
                };
                assert_eq!(captured, arguments);
                assert_sample_snapshot(returned, id, shape, cap, prefix);
                assert_live_sample(&report.steps[ret], activation, expand, returned);
                let ModuleEvent::Resume {
                    callee_activation,
                    dest: resumed,
                    value: ModuleResult::Owner(accepted),
                } = &report.steps[ret + 1].event
                else {
                    panic!("missing owner acceptance")
                };
                assert_eq!(*callee_activation, activation);
                assert_eq!(resumed, dest);
                assert_eq!(*resumed, CallDest::Owner(accepted.local));
                assert_sample_snapshot(accepted, id, shape, cap, prefix);
                assert_live_sample(&report.steps[ret + 1], 0, main, accepted);
                assert!(report.steps[ret + 2..].iter().any(|s| matches!(&s.event,
                    ModuleEvent::Operation(Event::At { index: 0, value, .. })
                        if value.shape == shape && value.value == sample)));
            } else {
                assert!(call.is_none());
            }
            let retired: Vec<_> = report
                .steps
                .iter()
                .filter_map(|s| match &s.event {
                    ModuleEvent::Operation(Event::Drop { retired }) => Some(retired),
                    _ => None,
                })
                .collect();
            assert_eq!(retired.len(), if factory { 2 } else { 1 });
            assert_sample_snapshot(
                retired[0],
                id,
                shape,
                if successful_first { cap } else { 0 },
                if successful_first { prefix } else { &[] },
            );
            if factory {
                assert_sample_snapshot(retired[1], 0, shape, 0, &[]);
            }
        }
    }

    // Existing native one-frame preparation remains deliberately closed.
    assert!(matches!(
        rable_logic::prepare_native_sequence_layout(proof),
        Err(rable_logic::NativeSequenceLayoutError::UnsupportedModule)
    ));
}

#[test]
fn flat_typed_sample_take_and_return_matches_all_full_histories() {
    let module = lower_sample(SAMPLE_TRANSFER);
    let proof = verify_sequence_module(&module).unwrap();
    check_sample_histories(&module, &proof, false);
}

#[test]
fn flat_typed_sample_fresh_then_transfer_preserves_suspended_peer() {
    let module = lower_sample(SAMPLE_FACTORY);
    let proof = verify_sequence_module(&module).unwrap();
    check_sample_histories(&module, &proof, true);
}

#[test]
fn typed_sample_rejects_moved_nominal_and_false_return_relations() {
    let moved = SAMPLE_TRANSFER.replace(
        "let expanded:Vec<Sample>=expand(samples);",
        "let expanded:Vec<Sample>=expand(samples);vec_drop(samples);",
    );
    let error = ir::lower_module(&rable_syntax::parse(&moved).unwrap()).unwrap_err();
    assert!(
        error.iter().any(|e| e.message.contains("use after move")),
        "{error:?}"
    );

    let wrong_nominal = format!(
        "struct Other {{ valid:bool, reading:i16, code:u8 }}\n{}",
        SAMPLE_TRANSFER
            .replace(
                "let mut samples:Vec<Sample>=vec_empty::<Sample>();",
                "let mut samples:Vec<Other>=vec_empty::<Other>();"
            )
            .replace("let item:Sample=new Sample", "let item:Other=new Other")
    );
    let error = ir::lower_module(&rable_syntax::parse(&wrong_nominal).unwrap()).unwrap_err();
    assert!(
        error.iter().any(|e| e
            .message
            .contains("taken owner must have exact shape and owner flavor")),
        "{error:?}"
    );

    let false_cap = SAMPLE_TRANSFER.replace(
        " ||\n    (proof_cap(result)==2 && proof_prefix(result)==proof_prefix(old(input)))",
        "",
    );
    assert_ne!(false_cap, SAMPLE_TRANSFER);
    let module = lower_sample(&false_cap);
    let Err(SequenceModuleProofError::UnexpectedOwnerReturn {
        site,
        arguments,
        actual,
        ..
    }) = verify_sequence_module(&module)
    else {
        panic!("growth contract must be refuted")
    };
    let (shape, sample) = sample_shape_and_value(&module);
    let [SequenceModuleArgument::Take(old)] = arguments.as_slice() else {
        panic!("entry owner snapshot")
    };
    let SequenceModuleResult::Owner(returned) = actual.as_ref() else {
        panic!("actual owner")
    };
    assert_eq!(
        (old.identity, old.shape, old.capacity, old.prefix.as_slice()),
        (0, shape, 1, std::slice::from_ref(&sample))
    );
    assert_eq!(
        (
            returned.identity,
            returned.shape,
            returned.capacity,
            returned.prefix.as_slice()
        ),
        (0, shape, 2, std::slice::from_ref(&sample))
    );
    let report = run_module(&module, &[R::Available, R::Available], ir::MAX_WORK as u64).unwrap();
    let ModuleCompletion::Postcondition { site: refuted } = report.completion else {
        panic!("false relation accepted by source reference")
    };
    assert_eq!(proof_location(refuted), site);
    assert!(
        !report
            .steps
            .iter()
            .any(|s| matches!(&s.event, ModuleEvent::Resume { .. }))
    );
    assert!(matches!(&report.steps.last().unwrap().event,
        ModuleEvent::Return { relation_holds: false, value: ModuleResult::Owner(value), .. }
        if value.capacity == 2 && value.initialized == [sample]));
}
