use rable_mir::BinOp;
use rable_mir::byte_buffer::Operand as O;
use rable_mir::resource_program::{
    CallArg, CallDest, ContractExpr, ContractKind, LocalKind, ParamMode, ResourceBlock,
    ResourceExit, ResourceFunction, ResourceLocal, ResourceOp as Op, ResourceParam,
    ResourceProgram, ResultMode, ReturnOrigin, ScalarType as Ty, Snapshot,
};
use rable_semantics::byte_vec::Value;
use rable_semantics::resource_reference::{
    Argument, Completion, Event, Fault, Incomplete, Permission, ReserveResponse as R, ReturnValue,
    run,
};

fn scalar(ty: Ty) -> ResourceLocal {
    ResourceLocal {
        kind: LocalKind::Scalar(ty),
        mutable: true,
    }
}

fn owner(mutable: bool) -> ResourceLocal {
    ResourceLocal {
        kind: LocalKind::Owner,
        mutable,
    }
}

fn param(local: usize, mode: ParamMode) -> ResourceParam {
    ResourceParam { local, mode }
}

fn function(
    name: &str,
    params: Vec<ResourceParam>,
    locals: Vec<ResourceLocal>,
    result: ResultMode,
    return_origin: Option<ReturnOrigin>,
    ops: Vec<Op>,
    exit: ResourceExit,
) -> ResourceFunction {
    ResourceFunction {
        name: name.into(),
        params,
        locals,
        result,
        return_origin,
        entry: 0,
        blocks: vec![ResourceBlock { ops, exit }],
        requires: vec![],
        ensures: vec![],
    }
}

fn expr(ty: Ty, kind: ContractKind) -> ContractExpr {
    ContractExpr { ty, kind }
}

fn u64_expr(v: u64) -> ContractExpr {
    expr(Ty::U64, ContractKind::U64(v))
}

fn len(s: Snapshot) -> ContractExpr {
    expr(Ty::U64, ContractKind::Len(s))
}

fn cap(s: Snapshot) -> ContractExpr {
    expr(Ty::U64, ContractKind::Cap(s))
}

fn at(s: Snapshot, index: ContractExpr) -> ContractExpr {
    expr(
        Ty::U8,
        ContractKind::At {
            owner: s,
            index: Box::new(index),
        },
    )
}

fn bin(ty: Ty, op: BinOp, left: ContractExpr, right: ContractExpr) -> ContractExpr {
    expr(
        ty,
        ContractKind::Binary {
            op,
            left: Box::new(left),
            right: Box::new(right),
        },
    )
}

fn same_prefix(left: Snapshot, old: Snapshot) -> ContractExpr {
    let index = || expr(Ty::U64, ContractKind::Binder(0));
    expr(
        Ty::Bool,
        ContractKind::Forall {
            binder: 0,
            lo: Box::new(u64_expr(0)),
            hi: Box::new(len(old)),
            body: Box::new(bin(
                Ty::Bool,
                BinOp::Eq,
                at(left, index()),
                at(old, index()),
            )),
        },
    )
}

fn program() -> ResourceProgram {
    let main = function(
        "main",
        vec![],
        vec![
            owner(true),
            owner(true),
            owner(true),
            scalar(Ty::Bool),
            scalar(Ty::U64),
        ],
        ResultMode::Scalar(Ty::U64),
        None,
        vec![
            Op::Empty { owner: 0 },
            Op::ReserveTo {
                owner: 0,
                capacity: O::U64(0),
                success: 3,
            },
            Op::Call {
                callee: 1,
                args: vec![],
                dest: CallDest::Owner(1),
            },
            Op::Call {
                callee: 3,
                args: vec![CallArg::Take(1)],
                dest: CallDest::Owner(2),
            },
            Op::Call {
                callee: 4,
                args: vec![CallArg::Mut(2)],
                dest: CallDest::Scalar(3),
            },
            Op::Call {
                callee: 5,
                args: vec![CallArg::Share(2), CallArg::Share(2)],
                dest: CallDest::Scalar(4),
            },
            Op::Drop { owner: 2 },
            Op::Drop { owner: 0 },
        ],
        ResourceExit::ReturnScalar(O::Local(4)),
    );
    let wrapper = function(
        "wrapper",
        vec![],
        vec![owner(false)],
        ResultMode::Owner,
        Some(ReturnOrigin::Fresh),
        vec![Op::Call {
            callee: 2,
            args: vec![],
            dest: CallDest::Owner(0),
        }],
        ResourceExit::ReturnOwner(0),
    );
    let make = function(
        "make",
        vec![],
        vec![owner(true), scalar(Ty::Bool)],
        ResultMode::Owner,
        Some(ReturnOrigin::Fresh),
        vec![
            Op::Empty { owner: 0 },
            Op::ReserveTo {
                owner: 0,
                capacity: O::U64(1),
                success: 1,
            },
            Op::Push {
                owner: 0,
                byte: O::U8(0),
                success: 1,
            },
        ],
        ResourceExit::ReturnOwner(0),
    );
    let mut identity = function(
        "identity",
        vec![param(0, ParamMode::Take)],
        vec![owner(false), owner(false)],
        ResultMode::Owner,
        Some(ReturnOrigin::TransferParam(0)),
        vec![Op::Move { source: 0, dest: 1 }],
        ResourceExit::ReturnOwner(1),
    );
    identity.ensures = vec![
        bin(
            Ty::Bool,
            BinOp::Eq,
            len(Snapshot::Result),
            len(Snapshot::Old(0)),
        ),
        bin(
            Ty::Bool,
            BinOp::Eq,
            cap(Snapshot::Result),
            cap(Snapshot::Old(0)),
        ),
        same_prefix(Snapshot::Result, Snapshot::Old(0)),
    ];
    let mut mutate = function(
        "mutate",
        vec![param(0, ParamMode::Mut)],
        vec![
            ResourceLocal {
                kind: LocalKind::Exclusive,
                mutable: false,
            },
            scalar(Ty::Bool),
        ],
        ResultMode::Scalar(Ty::Bool),
        None,
        vec![
            Op::ReserveTo {
                owner: 0,
                capacity: O::U64(2),
                success: 1,
            },
            Op::Push {
                owner: 0,
                byte: O::U8(255),
                success: 1,
            },
        ],
        ResourceExit::ReturnScalar(O::Local(1)),
    );
    mutate.ensures = vec![same_prefix(Snapshot::Current(0), Snapshot::Old(0))];
    let mut shared = function(
        "shared",
        vec![param(0, ParamMode::Share), param(1, ParamMode::Share)],
        vec![
            ResourceLocal {
                kind: LocalKind::Shared,
                mutable: false,
            },
            ResourceLocal {
                kind: LocalKind::Shared,
                mutable: false,
            },
            scalar(Ty::U64),
        ],
        ResultMode::Scalar(Ty::U64),
        None,
        vec![Op::Len { owner: 0, dest: 2 }],
        ResourceExit::ReturnScalar(O::Local(2)),
    );
    shared.ensures = vec![bin(
        Ty::Bool,
        BinOp::Eq,
        expr(Ty::U64, ContractKind::ResultScalar),
        len(Snapshot::Current(1)),
    )];
    ResourceProgram {
        functions: vec![main, wrapper, make, identity, mutate, shared],
        entry: 0,
    }
}

#[test]
fn nested_creation_transfer_borrow_alias_and_mixed_reservations() {
    let p = program();
    for a in [R::Available, R::Denied] {
        for b in [R::Available, R::Denied] {
            let report = run(&p, &[a, b], 65536).unwrap();
            let mut prefix = vec![];
            if a == R::Available {
                prefix.push(0);
            }
            if b == R::Available {
                prefix.push(255);
            }
            assert_eq!(
                report.completion,
                Completion::Returned(Value::U64(prefix.len() as u64))
            );
            assert_eq!(report.reserves_consumed, 2);
            assert_eq!(report.peak_owners, 2);
            assert!(report.live.is_empty());
            let created: Vec<_> = report
                .events
                .iter()
                .filter_map(|e| match e {
                    Event::Empty(s) => Some(s.id),
                    _ => None,
                })
                .collect();
            assert_eq!(created.len(), 2);
            assert_ne!(created[0], created[1]);
            for i in [1, 2, 3] {
                assert!(report.events.iter().any(|e| matches!(e, Event::Return {
                    function, result: ReturnValue::Owner(s), ..
                } if *function == i && s.id == created[1])));
            }
            assert!(report.events.iter().any(|e| matches!(e, Event::Enter {
                function: 5, arguments, ..
            } if matches!(&arguments[..],
                [Argument::Borrow(Permission::Shared, a), Argument::Borrow(Permission::Shared,b)]
                if a == b && a.id == created[1] && a.bytes == prefix))));
            assert!(report.events.iter().any(|e| matches!(e, Event::Drop(s)
                if s.id == created[0] && s.capacity == 0 && s.bytes.is_empty())));
            assert!(report.events.iter().any(|e| matches!(e, Event::Drop(s)
                if s.id == created[1] && s.bytes == prefix)));
            for event in &report.events {
                if let Event::Reserve {
                    before,
                    after,
                    success: false,
                    ..
                }
                | Event::Push {
                    before,
                    after,
                    success: false,
                    ..
                } = event
                {
                    assert_eq!(before, after);
                }
            }
        }
    }
}

#[test]
fn missing_response_and_fuel_are_not_returns() {
    let p = program();
    let r = run(&p, &[R::Available], 65536).unwrap();
    assert_eq!(
        r.completion,
        Completion::Incomplete(Incomplete::MissingReserveResponse)
    );
    assert_eq!(r.reserves_consumed, 1);
    assert_eq!(r.live.len(), 2);
    assert!(r.live.iter().any(|s| s.bytes == [0] && s.capacity == 1));
    let r = run(&p, &[R::Available, R::Available], 0).unwrap();
    assert_eq!(r.completion, Completion::Incomplete(Incomplete::Fuel));
}

#[test]
fn contradictory_postcondition_and_undefined_contract_are_distinguished() {
    let mut p = program();
    p.functions[3].ensures = vec![expr(Ty::Bool, ContractKind::Bool(false))];
    let r = run(&p, &[R::Available], 65536).unwrap();
    assert_eq!(r.completion, Completion::Fault(Fault::Postcondition));
    assert!(
        r.events
            .iter()
            .all(|e| !matches!(e, Event::Return { function: 3, .. }))
    );

    p.functions[3].ensures = vec![bin(
        Ty::Bool,
        BinOp::Eq,
        at(Snapshot::Result, u64_expr(0)),
        expr(Ty::U8, ContractKind::U8(0)),
    )];
    let r = run(&p, &[R::Denied], 65536).unwrap();
    assert_eq!(r.completion, Completion::Fault(Fault::UndefinedContract));
}

#[test]
fn contract_short_circuit_and_mathematical_arithmetic() {
    let mut p = program();
    let beyond = bin(
        Ty::Bool,
        BinOp::Gt,
        bin(Ty::U64, BinOp::Add, u64_expr(u64::MAX), u64_expr(1)),
        u64_expr(u64::MAX),
    );
    let guarded = bin(
        Ty::Bool,
        BinOp::Or,
        expr(Ty::Bool, ContractKind::Bool(true)),
        bin(
            Ty::Bool,
            BinOp::Eq,
            at(Snapshot::Result, u64_expr(64)),
            expr(Ty::U8, ContractKind::U8(0)),
        ),
    );
    p.functions[3].ensures = vec![beyond, guarded];
    let r = run(&p, &[R::Denied, R::Denied], 65536).unwrap();
    assert_eq!(r.completion, Completion::Returned(Value::U64(0)));
}

#[test]
fn unsupported_growth_does_not_fabricate_denial() {
    let mut p = program();
    p.functions[2].blocks[0].ops[1] = Op::ReserveTo {
        owner: 0,
        capacity: O::U64(65),
        success: 1,
    };
    let r = run(&p, &[R::Denied], 65536).unwrap();
    assert_eq!(
        r.completion,
        Completion::Incomplete(Incomplete::OutsideProfile)
    );
    assert_eq!(r.reserves_consumed, 0);
    assert!(
        r.events
            .iter()
            .all(|e| !matches!(e, Event::Reserve { target: 65, .. }))
    );
}

#[test]
fn structural_rejection_never_runs_invalid_alias_or_provenance() {
    let mut p = program();
    // Two same-origin aliases are not legal if one is exclusive.
    p.functions[5].params[1].mode = ParamMode::Mut;
    p.functions[5].locals[1].kind = LocalKind::Exclusive;
    let Op::Call { args, .. } = &mut p.functions[0].blocks[0].ops[5] else {
        panic!("call")
    };
    args[1] = CallArg::Mut(2);
    assert!(run(&p, &[R::Available, R::Available], 65536).is_err());
    let mut p = program();
    p.functions[3].return_origin = Some(ReturnOrigin::Fresh);
    assert!(run(&p, &[R::Available, R::Available], 65536).is_err());
}

#[test]
fn repeated_activation_mints_fresh_after_retirement() {
    let p = ResourceProgram {
        entry: 0,
        functions: vec![
            function(
                "main",
                vec![],
                vec![],
                ResultMode::Unit,
                None,
                vec![
                    Op::Call {
                        callee: 1,
                        args: vec![],
                        dest: CallDest::Unit,
                    },
                    Op::Call {
                        callee: 1,
                        args: vec![],
                        dest: CallDest::Unit,
                    },
                ],
                ResourceExit::ReturnUnit,
            ),
            function(
                "local",
                vec![],
                vec![owner(true)],
                ResultMode::Unit,
                None,
                vec![Op::Empty { owner: 0 }, Op::Drop { owner: 0 }],
                ResourceExit::ReturnUnit,
            ),
        ],
    };
    let r = run(&p, &[], 65536).unwrap();
    assert_eq!(r.completion, Completion::Returned(Value::Unit));
    let ids: Vec<_> = r
        .events
        .iter()
        .filter_map(|e| match e {
            Event::Empty(s) => Some(s.id),
            _ => None,
        })
        .collect();
    assert_eq!(ids.len(), 2);
    assert_ne!(ids[0], ids[1]);
    assert_eq!(r.peak_owners, 1);
}
