use rable_mir::BinOp;
use rable_mir::resource_program::*;

fn local(kind: LocalKind, mutable: bool) -> ResourceLocal {
    ResourceLocal { kind, mutable }
}
fn param(local: usize, mode: ParamMode) -> ResourceParam {
    ResourceParam { local, mode }
}
fn block(ops: Vec<ResourceOp>, exit: ResourceExit) -> ResourceBlock {
    ResourceBlock { ops, exit }
}
fn f(
    name: &str,
    params: Vec<ResourceParam>,
    locals: Vec<ResourceLocal>,
    result: ResultMode,
    return_origin: Option<ReturnOrigin>,
    blocks: Vec<ResourceBlock>,
) -> ResourceFunction {
    ResourceFunction {
        name: name.into(),
        params,
        locals,
        result,
        return_origin,
        entry: 0,
        blocks,
        requires: vec![],
        ensures: vec![],
    }
}
fn example() -> ResourceProgram {
    use LocalKind::*;
    use ResourceExit::*;
    use ResourceOp::*;
    use ScalarType::Bool;
    let make = f(
        "make",
        vec![],
        vec![local(Owner, true)],
        ResultMode::Owner,
        Some(ReturnOrigin::Fresh),
        vec![block(vec![Empty { owner: 0 }], ReturnOwner(0))],
    );
    let pass = f(
        "pass",
        vec![param(0, ParamMode::Take)],
        vec![local(Owner, false), local(Owner, true)],
        ResultMode::Owner,
        Some(ReturnOrigin::TransferParam(0)),
        vec![block(vec![Move { source: 0, dest: 1 }], ReturnOwner(1))],
    );
    let reserve = f(
        "reserve",
        vec![param(0, ParamMode::Mut)],
        vec![local(Exclusive, false), local(Scalar(Bool), false)],
        ResultMode::Scalar(Bool),
        None,
        vec![block(
            vec![ReserveTo {
                owner: 0,
                capacity: Operand::U64(1),
                success: 1,
            }],
            ReturnScalar(Operand::Local(1)),
        )],
    );
    let main = f(
        "main",
        vec![],
        vec![
            local(Owner, true),
            local(Scalar(Bool), false),
            local(Owner, false),
        ],
        ResultMode::Unit,
        None,
        vec![block(
            vec![
                Call {
                    callee: 0,
                    args: vec![],
                    dest: CallDest::Owner(0),
                },
                Call {
                    callee: 2,
                    args: vec![CallArg::Mut(0)],
                    dest: CallDest::Scalar(1),
                },
                Call {
                    callee: 1,
                    args: vec![CallArg::Take(0)],
                    dest: CallDest::Owner(2),
                },
                Drop { owner: 2 },
            ],
            ReturnUnit,
        )],
    );
    ResourceProgram {
        functions: vec![make, pass, reserve, main],
        entry: 3,
    }
}
#[test]
fn typed_call_transfers_and_peak() {
    let checked = check(&example()).unwrap();
    assert_eq!(
        checked
            .functions
            .iter()
            .map(|b| b.peak_owners)
            .collect::<Vec<_>>(),
        vec![1, 1, 0, 1]
    );
    assert_eq!(checked.functions[3].depth, 2);
}
#[test]
fn reject_wrong_provenance_and_ownership_leaks() {
    let mut p = example();
    p.functions[1].return_origin = Some(ReturnOrigin::Fresh);
    assert_eq!(check(&p).unwrap_err().issue, Issue::InvalidOrigin);
    let mut p = example();
    p.functions[0].locals.push(local(LocalKind::Owner, true));
    p.functions[0].blocks[0]
        .ops
        .push(ResourceOp::Empty { owner: 1 });
    assert_eq!(check(&p).unwrap_err().issue, Issue::OutstandingOwner);
    let mut p = example();
    p.functions[3].blocks[0].ops.pop();
    assert_eq!(check(&p).unwrap_err().issue, Issue::OutstandingOwner);
    let mut p = example();
    p.functions[3].blocks[0]
        .ops
        .push(ResourceOp::Drop { owner: 0 });
    assert_eq!(check(&p).unwrap_err().issue, Issue::OwnerNotLive);
    let mut p = example();
    p.functions[2].blocks[0]
        .ops
        .push(ResourceOp::Drop { owner: 0 });
    assert_eq!(check(&p).unwrap_err().issue, Issue::WrongType);
}
#[test]
fn rejects_borrow_alias_and_nested_forwarding_even_dead() {
    let mut p = example();
    p.functions[2].params.push(param(2, ParamMode::Share));
    p.functions[2].locals.push(local(LocalKind::Shared, false));
    let ResourceOp::Call { args, .. } = &mut p.functions[3].blocks[0].ops[1] else {
        panic!()
    };
    args.push(CallArg::Share(0));
    assert_eq!(check(&p).unwrap_err().issue, Issue::Alias);
    let mut p = example();
    p.functions[2]
        .locals
        .push(local(LocalKind::Scalar(ScalarType::Bool), false));
    p.functions[2].blocks.push(block(
        vec![ResourceOp::Call {
            callee: 2,
            args: vec![CallArg::Mut(0)],
            dest: CallDest::Scalar(2),
        }],
        ResourceExit::ReturnScalar(Operand::Bool(true)),
    ));
    assert_eq!(check(&p).unwrap_err().issue, Issue::WrongType);
}
#[test]
fn reject_unreachable_cycle_and_ownership_join_mismatch() {
    let mut p = example();
    p.functions[3].blocks.push(block(
        vec![ResourceOp::Call {
            callee: 3,
            args: vec![],
            dest: CallDest::Unit,
        }],
        ResourceExit::ReturnUnit,
    ));
    assert_eq!(check(&p).unwrap_err().issue, Issue::Cycle);
    let mut p = example();
    p.functions[3].blocks = vec![
        block(
            vec![ResourceOp::Empty { owner: 0 }],
            ResourceExit::Branch {
                condition: Operand::Bool(true),
                then_block: 1,
                else_block: 2,
            },
        ),
        block(vec![ResourceOp::Drop { owner: 0 }], ResourceExit::Goto(3)),
        block(vec![], ResourceExit::Goto(3)),
        block(vec![], ResourceExit::ReturnUnit),
    ];
    assert_eq!(check(&p).unwrap_err().issue, Issue::OwnerJoin);
}
#[test]
fn global_peak_counts_retained_callers() {
    let mut p = example();
    let main = &mut p.functions[3];
    for _ in 0..4 {
        main.locals.push(local(LocalKind::Owner, true));
    }
    let mut ops = vec![];
    for id in 3..7 {
        ops.push(ResourceOp::Empty { owner: id });
    }
    ops.append(&mut main.blocks[0].ops);
    for id in 3..7 {
        ops.push(ResourceOp::Drop { owner: id });
    }
    main.blocks[0].ops = ops;
    assert_eq!(check(&p).unwrap_err().issue, Issue::ResourcePeak);
}
#[test]
fn contract_context_and_scalar_types_are_checked() {
    let mut p = example();
    p.functions[2].requires.push(ContractExpr {
        ty: ScalarType::Bool,
        kind: ContractKind::Binary {
            op: BinOp::Eq,
            left: Box::new(ContractExpr {
                ty: ScalarType::U64,
                kind: ContractKind::Len(Snapshot::Old(0)),
            }),
            right: Box::new(ContractExpr {
                ty: ScalarType::U64,
                kind: ContractKind::U64(0),
            }),
        },
    });
    assert_eq!(check(&p).unwrap_err().issue, Issue::InvalidContract);
    let mut p = example();
    p.functions[1].ensures.push(ContractExpr {
        ty: ScalarType::Bool,
        kind: ContractKind::Binary {
            op: BinOp::Eq,
            left: Box::new(ContractExpr {
                ty: ScalarType::U64,
                kind: ContractKind::Len(Snapshot::Current(0)),
            }),
            right: Box::new(ContractExpr {
                ty: ScalarType::U64,
                kind: ContractKind::U64(0),
            }),
        },
    });
    assert_eq!(check(&p).unwrap_err().issue, Issue::InvalidContract);
    let mut p = example();
    p.functions[3].blocks[0].ops[1] = ResourceOp::Assign {
        dest: 1,
        value: Operand::Local(0),
    };
    assert_eq!(check(&p).unwrap_err().issue, Issue::WrongType);
}
