//! Independent ordinary transfer observations. Entry old snapshots are
//! immutable mathematical values; the actual owner identity moves once.
use rable_mir::Ty;
use rable_mir::owned_sequence::{
    self as ir, Block, CallArg, CallDest, CapacityTerm, CopyTerm, Effect, Exit, FunctionResult,
    LocalDecl, LocalKind, Op, Operand, OwnerOrigin, OwnerRelation, OwnerState, PrefixTerm,
    ReturnAlternative, ReturnRelation, SequenceFunction, SequenceModule, Value,
};
use rable_semantics::owned_sequence_reference::{
    Event, ModuleArgument, ModuleCompletion, ModuleEvent, ModuleRejected, ModuleReport,
    ModuleResult, run_module,
};
use rable_semantics::resource_reference::ReserveResponse as R;

const FUEL: u64 = 65_536;
const ROOT: usize = 0;
const CREATE: usize = 1;
const MERGE: usize = 2;
const PASS: usize = 3;

fn local(kind: LocalKind, mutable: bool) -> LocalDecl {
    LocalDecl { kind, mutable }
}
fn literal(shape: usize, value: Value) -> Operand {
    Operand::Literal { shape, value }
}
fn add_shape(shapes: &mut Vec<Ty>, ty: Ty) -> usize {
    if let Some(i) = shapes.iter().position(|t| t == &ty) {
        i
    } else {
        let i = shapes.len();
        shapes.push(ty);
        i
    }
}
fn relation(origin: OwnerOrigin, states: Vec<OwnerState>) -> ReturnRelation {
    ReturnRelation::Owner(OwnerRelation { origin, states })
}
fn old_state(owner: usize) -> OwnerState {
    OwnerState {
        capacity: CapacityTerm::OldCapacity(owner),
        prefix: PrefixTerm::OldPrefix(owner),
    }
}
fn program(ty: Ty, a: Value, b: Value) -> SequenceModule {
    let mut shapes = vec![ty];
    let bool = add_shape(&mut shapes, Ty::Bool);
    let u64 = add_shape(&mut shapes, Ty::U64);
    let number = |n| literal(u64, Value::U64(n));
    let alloc = vec![Effect::Alloc];
    let main = SequenceFunction {
        name: "main".into(),
        params: vec![],
        entry: 0,
        locals: vec![
            local(
                LocalKind::Owner(rable_mir::owned_sequence::OwnerType::vector(0)),
                false,
            ), // suspended peer0
            local(
                LocalKind::Owner(rable_mir::owned_sequence::OwnerType::vector(0)),
                false,
            ), // suspended peer1
            local(
                LocalKind::Owner(rable_mir::owned_sequence::OwnerType::vector(0)),
                false,
            ), // first fresh result
            local(
                LocalKind::Owner(rable_mir::owned_sequence::OwnerType::vector(0)),
                false,
            ), // second fresh result
            local(
                LocalKind::Owner(rable_mir::owned_sequence::OwnerType::vector(0)),
                true,
            ), // transferred result
            local(LocalKind::Value(0), false), // Some payload
        ],
        blocks: vec![
            Block {
                ops: vec![
                    Op::Empty { owner: 0 },
                    Op::Empty { owner: 1 },
                    Op::Call {
                        callee: CREATE,
                        args: vec![CallArg::Copy(literal(0, a.clone()))],
                        dest: CallDest::Owner(2),
                    },
                    Op::Call {
                        callee: CREATE,
                        args: vec![CallArg::Copy(literal(0, b.clone()))],
                        dest: CallDest::Owner(3),
                    },
                    Op::Call {
                        callee: MERGE,
                        args: vec![
                            CallArg::Take(2),
                            CallArg::Take(3),
                            CallArg::Copy(literal(0, b.clone())),
                        ],
                        dest: CallDest::Owner(4),
                    },
                ],
                exit: Exit::TryPop {
                    owner: 4,
                    dest: 5,
                    some_block: 1,
                    none_block: 2,
                },
            },
            Block {
                ops: vec![
                    Op::Drop { owner: 0 },
                    Op::Drop { owner: 1 },
                    Op::Drop { owner: 4 },
                ],
                exit: Exit::Return(Some(Operand::Local(5))),
            },
            Block {
                ops: vec![
                    Op::Drop { owner: 0 },
                    Op::Drop { owner: 1 },
                    Op::Drop { owner: 4 },
                ],
                exit: Exit::Return(Some(literal(0, a.clone()))),
            },
        ],
        result: FunctionResult::Copy(0),
        effects: alloc.clone(),
        returns: ReturnRelation::Copy(vec![
            ReturnAlternative::Literal(a),
            ReturnAlternative::Literal(b),
        ]),
    };
    let create = SequenceFunction {
        name: "create".into(),
        params: vec![0],
        entry: 0,
        locals: vec![
            local(LocalKind::Value(0), false),
            local(
                LocalKind::Owner(rable_mir::owned_sequence::OwnerType::vector(0)),
                true,
            ),
            local(LocalKind::Value(bool), true),
        ],
        blocks: vec![Block {
            ops: vec![
                Op::Empty { owner: 1 },
                Op::ReserveTo {
                    owner: 1,
                    target: number(2),
                    success: 2,
                },
                Op::Push {
                    owner: 1,
                    value: Operand::Local(0),
                    success: 2,
                },
            ],
            exit: Exit::ReturnOwner(1),
        }],
        result: FunctionResult::Owner(rable_mir::owned_sequence::OwnerType::vector(0)),
        effects: alloc.clone(),
        returns: relation(
            OwnerOrigin::Fresh,
            vec![
                OwnerState {
                    capacity: CapacityTerm::Literal(0),
                    prefix: PrefixTerm::Literal(vec![]),
                },
                OwnerState {
                    capacity: CapacityTerm::Literal(2),
                    prefix: PrefixTerm::Literal(vec![CopyTerm::Param(0)]),
                },
            ],
        ),
    };
    let merge = SequenceFunction {
        name: "merge".into(),
        params: vec![0, 1, 2],
        entry: 0,
        locals: vec![
            local(
                LocalKind::Owner(rable_mir::owned_sequence::OwnerType::vector(0)),
                false,
            ),
            local(
                LocalKind::Owner(rable_mir::owned_sequence::OwnerType::vector(0)),
                false,
            ),
            local(LocalKind::Value(0), false),
            local(
                LocalKind::Owner(rable_mir::owned_sequence::OwnerType::vector(0)),
                true,
            ),
            local(LocalKind::Value(bool), true),
            local(
                LocalKind::Owner(rable_mir::owned_sequence::OwnerType::vector(0)),
                false,
            ),
        ],
        blocks: vec![Block {
            ops: vec![
                Op::Move { source: 0, dest: 3 },
                Op::Push {
                    owner: 3,
                    value: Operand::Local(2),
                    success: 4,
                },
                // The second push is full even when the first one succeeds.
                Op::Push {
                    owner: 3,
                    value: Operand::Local(2),
                    success: 4,
                },
                Op::Drop { owner: 1 },
                Op::Call {
                    callee: PASS,
                    args: vec![CallArg::Take(3)],
                    dest: CallDest::Owner(5),
                },
            ],
            exit: Exit::ReturnOwner(5),
        }],
        result: FunctionResult::Owner(rable_mir::owned_sequence::OwnerType::vector(0)),
        effects: alloc.clone(),
        returns: relation(
            OwnerOrigin::TransferParam(0),
            vec![
                old_state(0),
                OwnerState {
                    capacity: CapacityTerm::OldCapacity(0),
                    prefix: PrefixTerm::Append {
                        owner_param: 0,
                        value: CopyTerm::Param(2),
                    },
                },
            ],
        ),
    };
    let pass = SequenceFunction {
        name: "pass".into(),
        params: vec![0],
        entry: 0,
        locals: vec![local(
            LocalKind::Owner(rable_mir::owned_sequence::OwnerType::vector(0)),
            false,
        )],
        blocks: vec![Block {
            ops: vec![],
            exit: Exit::ReturnOwner(0),
        }],
        result: FunctionResult::Owner(rable_mir::owned_sequence::OwnerType::vector(0)),
        effects: alloc,
        returns: relation(OwnerOrigin::TransferParam(0), vec![old_state(0)]),
    };
    SequenceModule {
        shapes,
        functions: vec![main, create, merge, pass],
        entry: ROOT,
    }
}

fn replay(report: &ModuleReport, a: &Value, b: &Value, responses: [R; 2]) {
    let first = responses[0] == R::Available;
    let second = responses[1] == R::Available;
    assert_eq!(
        report.completion,
        ModuleCompletion::Returned(Some(if first { b.clone() } else { a.clone() }))
    );
    assert_eq!(report.reserves_consumed, 2);
    assert_eq!(report.peak_owners, 4);
    assert_eq!(report.peak_depth, 3);
    assert_eq!(
        report.peak_cells,
        (u64::from(first) + u64::from(second))
            * 2
            * match a {
                Value::Record { .. } => 2,
                _ => 1,
            }
    );
    assert!(report.live.is_empty());
    let first_entry = report
        .steps
        .iter()
        .find(|step| {
            step.site.function == CREATE && matches!(step.event, ModuleEvent::Enter { .. })
        })
        .unwrap();
    let peers = first_entry.live.clone();
    assert_eq!(peers.len(), 2);
    assert_ne!(peers[0].owner.id, peers[1].owner.id);
    let mut created = Vec::new();
    let mut returns = Vec::new();
    let mut enters = Vec::new();
    let mut calls = Vec::new();
    let mut resumed = Vec::new();
    let mut retired = Vec::new();
    let mut final_pop = None;
    for step in &report.steps {
        if step.site.activation != ROOT {
            assert!(peers.iter().all(|peer| step.live.contains(peer)));
        }
        let mut ids = step.live.iter().map(|s| s.owner.id).collect::<Vec<_>>();
        let count = ids.len();
        ids.sort();
        ids.dedup();
        assert_eq!(count, ids.len(), "duplicated authority {step:?}");
        match &step.event {
            ModuleEvent::Call {
                callee,
                callee_activation,
                arguments,
                dest,
            } => {
                calls.push((
                    step.site.activation,
                    *callee,
                    *callee_activation,
                    arguments.clone(),
                    *dest,
                ));
            }
            ModuleEvent::Enter { caller, arguments } => {
                enters.push((
                    step.site.activation,
                    step.site.function,
                    *caller,
                    arguments.clone(),
                    step.live.clone(),
                ));
            }
            ModuleEvent::Return {
                caller: _,
                arguments,
                value,
                relation_holds,
            } => {
                assert!(*relation_holds);
                if let ModuleResult::Owner(owner) = value {
                    assert!(
                        step.live
                            .iter()
                            .any(|s| s.activation == step.site.activation && s.owner == *owner),
                        "return is still callee-owned"
                    );
                    returns.push((step.site.activation, arguments.clone(), owner.clone()));
                }
            }
            ModuleEvent::Resume {
                callee_activation,
                dest,
                value: ModuleResult::Owner(owner),
            } => {
                assert!(
                    step.live
                        .iter()
                        .any(|s| s.activation == step.site.activation && s.owner == *owner)
                );
                assert_eq!(*dest, CallDest::Owner(owner.local));
                resumed.push((*callee_activation, step.site.activation, owner.clone()));
            }
            ModuleEvent::Operation(Event::Empty { owner }) => {
                let snapshot = step
                    .live
                    .iter()
                    .find(|s| s.activation == step.site.activation && s.owner.local == *owner)
                    .unwrap();
                created.push(snapshot.owner.id);
            }
            ModuleEvent::Operation(Event::Drop { retired: old }) => retired.push(old.id),
            ModuleEvent::Operation(Event::TryPop { old, .. }) => final_pop = Some(old.clone()),
            _ => (),
        }
    }
    assert_eq!(created.len(), 4);
    assert_eq!(
        calls
            .iter()
            .map(|(from, f, to, _, _)| (*from, *f, *to))
            .collect::<Vec<_>>(),
        [(0, CREATE, 1), (0, CREATE, 2), (0, MERGE, 3), (3, PASS, 4)]
    );
    assert_eq!(
        enters.iter().map(|(a, f, ..)| (*a, *f)).collect::<Vec<_>>(),
        [(0, ROOT), (1, CREATE), (2, CREATE), (3, MERGE), (4, PASS)]
    );
    assert_eq!(
        returns
            .iter()
            .map(|(a, _, s)| (*a, s.id))
            .collect::<Vec<_>>(),
        [
            (1, created[2]),
            (2, created[3]),
            (4, created[2]),
            (3, created[2])
        ]
    );
    assert_eq!(
        resumed
            .iter()
            .map(|(from, to, s)| (*from, *to, s.local, s.id))
            .collect::<Vec<_>>(),
        [
            (1, 0, 2, created[2]),
            (2, 0, 3, created[3]),
            (4, 3, 5, created[2]),
            (3, 0, 4, created[2])
        ]
    );
    let first_expected = if first { vec![a.clone()] } else { vec![] };
    let second_expected = if second { vec![b.clone()] } else { vec![] };
    let merged = if first {
        vec![a.clone(), b.clone()]
    } else {
        vec![]
    };
    assert_eq!(returns[0].2.initialized, first_expected);
    assert_eq!(returns[0].2.capacity, 2 * u64::from(first));
    assert_eq!(returns[1].2.initialized, second_expected);
    assert_eq!(returns[1].2.capacity, 2 * u64::from(second));
    assert_eq!(returns[2].2.initialized, merged);
    assert_eq!(returns[3].2.initialized, merged);
    let merge_args = &calls[2].3;
    let [
        ModuleArgument::Take(first_arg),
        ModuleArgument::Take(second_arg),
        ModuleArgument::Copy(value),
    ] = merge_args.as_slice()
    else {
        panic!()
    };
    assert_eq!(first_arg.id, created[2]);
    assert_eq!(first_arg.local, 2);
    assert_eq!(first_arg.initialized, first_expected);
    assert_eq!(second_arg.id, created[3]);
    assert_eq!(second_arg.local, 3);
    assert_eq!(second_arg.initialized, second_expected);
    assert_eq!(value.value, *b);
    assert_eq!(enters[3].3, *merge_args);
    assert_eq!(enters[3].4.len(), 4);
    assert_eq!(
        enters[3]
            .4
            .iter()
            .map(|s| (s.activation, s.owner.local))
            .collect::<Vec<_>>(),
        [(0, 0), (0, 1), (3, 0), (3, 1)]
    );
    assert_eq!(
        returns[3].1, *merge_args,
        "old args unaffected by callee mutation or drop"
    );
    let [ModuleArgument::Take(nested)] = calls[3].3.as_slice() else {
        panic!()
    };
    assert_eq!(nested.id, created[2]);
    assert_eq!(nested.local, 3);
    assert_eq!(nested.initialized, merged);
    assert_eq!(
        final_pop.unwrap().map(|x| x.value),
        if first { Some(b.clone()) } else { None }
    );
    assert_eq!(retired, [created[3], created[0], created[1], created[2]]);
}

fn sample(a: i16, b: u64) -> Value {
    Value::Record {
        name: "Sample".into(),
        fields: vec![Value::I16(a), Value::U64(b)],
    }
}

#[test]
fn transfer_and_fresh_exact_prefix_peer_and_identity_all_schedules() {
    let cases = [
        (Ty::I16, Value::I16(i16::MIN), Value::I16(i16::MAX)),
        (
            Ty::Array(Box::new(Ty::U8), 0),
            Value::Array(vec![]),
            Value::Array(vec![]),
        ),
        (
            Ty::Record {
                name: "Sample".into(),
                fields: vec![("reading".into(), Ty::I16), ("tag".into(), Ty::U64)],
            },
            sample(-7, 1),
            sample(9, 2),
        ),
    ];
    for (ty, a, b) in cases {
        let p = program(ty, a.clone(), b.clone());
        for x in [R::Available, R::Denied] {
            for y in [R::Available, R::Denied] {
                let responses = [x, y];
                replay(
                    &run_module(&p, &responses, FUEL).unwrap(),
                    &a,
                    &b,
                    responses,
                );
            }
        }
    }
}

#[test]
fn wrong_owner_state_stops_before_transferring_result_even_with_right_origin() {
    let mut p = program(Ty::U8, Value::U8(42), Value::U8(99));
    p.functions[MERGE].returns = relation(OwnerOrigin::TransferParam(0), vec![old_state(0)]);
    let r = run_module(&p, &[R::Available, R::Denied], FUEL).unwrap();
    let ModuleCompletion::Postcondition { site } = r.completion else {
        panic!("{r:?}")
    };
    assert_eq!((site.function, site.activation), (MERGE, 3));
    let step = r.steps.last().unwrap();
    let ModuleEvent::Return {
        arguments,
        value: ModuleResult::Owner(actual),
        relation_holds,
        ..
    } = &step.event
    else {
        panic!()
    };
    assert!(!relation_holds);
    let ModuleArgument::Take(old) = &arguments[0] else {
        panic!()
    };
    assert_eq!(actual.id, old.id);
    assert_eq!(actual.initialized, [Value::U8(42), Value::U8(99)]);
    assert_eq!(old.initialized, [Value::U8(42)]);
    assert_eq!(actual.capacity, old.capacity);
    assert!(
        r.live
            .iter()
            .any(|s| s.activation == 3 && s.owner == *actual)
    );
    assert!(!r.steps.iter().any(|step| matches!(
        &step.event,
        ModuleEvent::Resume {
            callee_activation: 3,
            ..
        }
    )));
}

#[test]
fn fresh_provenance_does_not_prove_a_wrong_capacity() {
    let mut p = program(Ty::U8, Value::U8(42), Value::U8(99));
    p.functions[CREATE].returns = relation(
        OwnerOrigin::Fresh,
        vec![OwnerState {
            capacity: CapacityTerm::Literal(1),
            prefix: PrefixTerm::Literal(vec![CopyTerm::Param(0)]),
        }],
    );
    let r = run_module(&p, &[R::Available], FUEL).unwrap();
    let ModuleCompletion::Postcondition { site } = r.completion else {
        panic!("{r:?}")
    };
    assert_eq!((site.function, site.activation), (CREATE, 1));
    let ModuleEvent::Return {
        value: ModuleResult::Owner(actual),
        relation_holds,
        ..
    } = &r.steps.last().unwrap().event
    else {
        panic!()
    };
    assert!(!relation_holds);
    assert_eq!(actual.capacity, 2);
    assert_eq!(actual.initialized, [Value::U8(42)]);
    assert!(
        r.live
            .iter()
            .any(|s| s.activation == 1 && s.owner == *actual)
    );
}

#[test]
fn fresh_from_nested_creator_and_taken_owner_copy_or_unit_return() {
    let mut p = program(Ty::U8, Value::U8(42), Value::U8(99));
    let wrapper = p.functions.len();
    let mut nested = p.functions[CREATE].clone();
    nested.name = "fresh_wrapper".into();
    nested.locals.truncate(2);
    nested.blocks = vec![Block {
        ops: vec![Op::Call {
            callee: CREATE,
            args: vec![CallArg::Copy(Operand::Local(0))],
            dest: CallDest::Owner(1),
        }],
        exit: Exit::ReturnOwner(1),
    }];
    p.functions.push(nested);
    let Op::Call { callee, .. } = &mut p.functions[ROOT].blocks[0].ops[2] else {
        panic!()
    };
    *callee = wrapper;
    let dispose = p.functions.len();
    p.functions.push(SequenceFunction {
        name: "dispose".into(),
        params: vec![0],
        entry: 0,
        locals: vec![local(
            LocalKind::Owner(rable_mir::owned_sequence::OwnerType::vector(0)),
            false,
        )],
        blocks: vec![Block {
            ops: vec![Op::Drop { owner: 0 }],
            exit: Exit::Return(None),
        }],
        result: FunctionResult::Unit,
        effects: vec![Effect::Alloc],
        returns: ReturnRelation::Unit,
    });
    let read = p.functions.len();
    let size = p.shapes.iter().position(|t| t == &Ty::U64).unwrap();
    p.functions.push(SequenceFunction {
        name: "consume_len".into(),
        params: vec![0],
        entry: 0,
        locals: vec![
            local(
                LocalKind::Owner(rable_mir::owned_sequence::OwnerType::vector(0)),
                false,
            ),
            local(LocalKind::Value(size), false),
        ],
        blocks: vec![Block {
            ops: vec![Op::Len { owner: 0, dest: 1 }, Op::Drop { owner: 0 }],
            exit: Exit::Return(Some(Operand::Local(1))),
        }],
        result: FunctionResult::Copy(size),
        effects: vec![Effect::Alloc],
        returns: ReturnRelation::Copy(vec![ReturnAlternative::Literal(Value::U64(0))]),
    });
    let dest = p.functions[ROOT].locals.len();
    p.functions[ROOT]
        .locals
        .push(local(LocalKind::Value(size), true));
    for block in &mut p.functions[ROOT].blocks[1..] {
        block.ops[0] = Op::Call {
            callee: dispose,
            args: vec![CallArg::Take(0)],
            dest: CallDest::Unit,
        };
        block.ops[1] = Op::Call {
            callee: read,
            args: vec![CallArg::Take(1)],
            dest: CallDest::Copy(dest),
        };
    }
    let r = run_module(&p, &[R::Available, R::Denied], FUEL).unwrap();
    assert_eq!(
        r.completion,
        ModuleCompletion::Returned(Some(Value::U8(99)))
    );
    let owner_returns = r
        .steps
        .iter()
        .filter_map(|s| match &s.event {
            ModuleEvent::Return {
                value: ModuleResult::Owner(owner),
                ..
            } => Some((s.site.function, owner)),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(owner_returns[0].0, CREATE);
    assert_eq!(owner_returns[1].0, wrapper);
    assert_eq!(owner_returns[0].1.id, owner_returns[1].1.id);
    for (f, expected) in [
        (dispose, ModuleResult::Unit),
        (
            read,
            ModuleResult::Copy(rable_semantics::owned_sequence_reference::TypedValue {
                shape: size,
                value: Value::U64(0),
            }),
        ),
    ] {
        let step = r
            .steps
            .iter()
            .find(|step| {
                step.site.function == f && matches!(step.event, ModuleEvent::Return { .. })
            })
            .unwrap();
        let ModuleEvent::Return {
            arguments, value, ..
        } = &step.event
        else {
            panic!()
        };
        let [ModuleArgument::Take(old)] = arguments.as_slice() else {
            panic!()
        };
        assert_eq!(*value, expected);
        assert!(step.live.iter().all(|owner| owner.owner.id != old.id));
    }
}

#[test]
fn interrupted_owner_packets_remain_unique_visible_authority() {
    use rable_semantics::owned_sequence_reference::Incomplete;
    let p = program(Ty::U8, Value::U8(42), Value::U8(99));
    let full = run_module(&p, &[R::Available; 2], FUEL).unwrap();
    let mut entry_cuts = 0;
    let mut return_cuts = 0;
    // Every strict fuel prefix of this deterministic history remains
    // incomplete, including the observation boundary immediately after
    // transferring ownership but before entering/resuming the frame.
    for fuel in 0..full.fuel_used {
        let r = run_module(&p, &[R::Available; 2], fuel).unwrap();
        assert_eq!(r.completion, ModuleCompletion::Incomplete(Incomplete::Fuel));
        let mut ids = r.live.iter().map(|s| s.owner.id).collect::<Vec<_>>();
        let count = ids.len();
        ids.sort();
        ids.dedup();
        assert_eq!(count, ids.len());
        let Some(last) = r.steps.last() else { continue };
        match &last.event {
            ModuleEvent::Call {
                callee_activation,
                arguments,
                ..
            } => {
                for argument in arguments {
                    if let ModuleArgument::Take(old) = argument {
                        entry_cuts += 1;
                        let current = r.live.iter().find(|s| s.owner.id == old.id).unwrap();
                        assert_eq!(current.activation, *callee_activation);
                        assert_eq!(current.owner.initialized, old.initialized);
                        assert_eq!(current.owner.capacity, old.capacity);
                    }
                }
            }
            ModuleEvent::Return {
                caller: Some(caller),
                value: ModuleResult::Owner(old),
                relation_holds: true,
                ..
            } => {
                return_cuts += 1;
                let current = r.live.iter().find(|s| s.owner.id == old.id).unwrap();
                assert_eq!(current.activation, caller.activation);
                assert_eq!(current.owner.initialized, old.initialized);
                assert_eq!(current.owner.capacity, old.capacity);
            }
            _ => (),
        }
    }
    assert!(entry_cuts > 0 && return_cuts > 0);
}

#[test]
fn invalid_transfer_roles_origins_and_cleanup_are_structural_rejections() {
    let p = program(Ty::U8, Value::U8(42), Value::U8(99));
    let mut dup = p.clone();
    let Op::Call { args, .. } = &mut dup.functions[ROOT].blocks[0].ops[4] else {
        panic!()
    };
    args[1] = CallArg::Take(2);
    let mut alias = p.clone();
    let Op::Call { dest, .. } = &mut alias.functions[ROOT].blocks[0].ops[4] else {
        panic!()
    };
    *dest = CallDest::Owner(2);
    let mut leak = p.clone();
    leak.functions[MERGE].blocks[0].ops.remove(3);
    let mut fake = p.clone();
    fake.functions[PASS].returns = relation(OwnerOrigin::Fresh, vec![old_state(0)]);
    let mut copied = p.clone();
    let Op::Call { args, .. } = &mut copied.functions[ROOT].blocks[0].ops[4] else {
        panic!()
    };
    args[0] = CallArg::Copy(Operand::Local(2));
    let mut old_use = p.clone();
    old_use.functions[ROOT].blocks[0]
        .ops
        .push(Op::Drop { owner: 2 });
    for bad in [dup, alias, leak, fake, copied, old_use] {
        assert!(matches!(
            run_module(&bad, &[], FUEL),
            Err(ModuleRejected::Structural(_))
        ));
    }
    let f = &p.functions[CREATE];
    let legacy = ir::SequenceProgram {
        shapes: p.shapes.clone(),
        locals: f.locals.clone(),
        entry: f.entry,
        blocks: f.blocks.clone(),
        result: Some(0),
    };
    assert!(rable_semantics::owned_sequence_reference::run(&legacy, &[], FUEL).is_err());
}
