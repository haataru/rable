use rable_mir::owned_sequence::*;
use rable_mir::{LocalId, Ty};

fn owner(shape: ShapeId, mutable: bool) -> LocalDecl {
    LocalDecl {
        kind: LocalKind::Owner(OwnerType::vector(shape)),
        mutable,
    }
}
fn block(ops: Vec<Op>, exit: Exit) -> Block {
    Block { ops, exit }
}
fn transfer(param: LocalId) -> ReturnRelation {
    ReturnRelation::Owner(OwnerRelation {
        origin: OwnerOrigin::TransferParam(param),
        states: vec![OwnerState {
            capacity: CapacityTerm::OldCapacity(param),
            prefix: PrefixTerm::OldPrefix(param),
        }],
    })
}
fn fresh() -> ReturnRelation {
    ReturnRelation::Owner(OwnerRelation {
        origin: OwnerOrigin::Fresh,
        states: vec![OwnerState {
            capacity: CapacityTerm::Literal(0),
            prefix: PrefixTerm::Literal(vec![]),
        }],
    })
}
fn base() -> SequenceModule {
    SequenceModule {
        shapes: vec![Ty::U8, Ty::U16],
        entry: 0,
        functions: vec![
            SequenceFunction {
                name: "main".into(),
                params: vec![],
                locals: vec![owner(0, true); 5],
                entry: 0,
                blocks: vec![block(
                    vec![
                        Op::Empty { owner: 0 },
                        Op::Empty { owner: 1 },
                        Op::Empty { owner: 2 },
                        Op::Empty { owner: 3 },
                        Op::Call {
                            callee: 1,
                            args: vec![CallArg::Take(0)],
                            dest: CallDest::Owner(4),
                        },
                        Op::Drop { owner: 1 },
                        Op::Drop { owner: 2 },
                        Op::Drop { owner: 3 },
                        Op::Drop { owner: 4 },
                    ],
                    Exit::Return(None),
                )],
                result: FunctionResult::Unit,
                effects: vec![Effect::Alloc],
                returns: ReturnRelation::Unit,
            },
            SequenceFunction {
                name: "relay".into(),
                params: vec![0],
                locals: vec![owner(0, false)],
                entry: 0,
                blocks: vec![block(vec![], Exit::ReturnOwner(0))],
                result: FunctionResult::Owner(OwnerType::vector(0)),
                effects: vec![Effect::Alloc],
                returns: transfer(0),
            },
        ],
    }
}
fn rejected(p: &SequenceModule) -> Issue {
    check_module(p).unwrap_err().issue
}

#[test]
fn transfer_peak_counts_exactly_once_and_legacy_gate_refuses() {
    let p = base();
    let bounds = check_module(&p).unwrap();
    // Entry owner parameter is counted even when the helper immediately
    // returns. Four live caller owners remain four over the call, not five.
    assert_eq!(bounds.functions[1].peak_owners, 1);
    assert_eq!((bounds.peak_owners, bounds.peak_cells), (4, 256));
    assert_eq!(
        check_copy_module(&p).unwrap_err().issue,
        Issue::UnsupportedOwnerTransfer
    );

    let mut p = base();
    p.functions[1].locals.push(owner(0, true));
    p.functions[1].blocks[0].ops = vec![Op::Empty { owner: 1 }, Op::Drop { owner: 1 }];
    let d = check_module(&p).unwrap_err();
    assert_eq!(
        (d.function, d.op, d.issue),
        (Some(0), Some(4), Issue::ResourcePeak)
    );
}

#[test]
fn nested_transfer_preserves_parameter_origin_and_fresh_provider() {
    let mut p = base();
    let mut inner = p.functions[1].clone();
    inner.name = "inner".into();
    p.functions.push(inner);
    p.functions[1].locals.push(owner(0, false));
    p.functions[1].blocks[0] = block(
        vec![Op::Call {
            callee: 2,
            args: vec![CallArg::Take(0)],
            dest: CallDest::Owner(1),
        }],
        Exit::ReturnOwner(1),
    );
    assert_eq!(check_module(&p).unwrap().call_depth, 3);

    // Replacing an input by a freshly produced owner is a different
    // provenance; a same-input claim is rejected through the nested call.
    p.functions[2].locals.push(owner(0, false));
    p.functions[2].blocks[0] = block(
        vec![Op::Drop { owner: 0 }, Op::Empty { owner: 1 }],
        Exit::ReturnOwner(1),
    );
    p.functions[2].returns = fresh();
    assert_eq!(rejected(&p), Issue::InvalidOrigin);
    p.functions[1].returns = fresh();
    assert_eq!(check_module(&p).unwrap().peak_owners, 4);
}

#[test]
fn exact_modes_alias_move_scope_and_return_provenance() {
    let mut p = base();
    p.functions[0].blocks[0].ops[4] = Op::Call {
        callee: 1,
        args: vec![CallArg::Copy(Operand::Local(0))],
        dest: CallDest::Owner(4),
    };
    assert_eq!(rejected(&p), Issue::WrongType);
    let mut p = base();
    p.functions[0].blocks[0].ops[4] = Op::Call {
        callee: 1,
        args: vec![CallArg::Take(0)],
        dest: CallDest::Owner(0),
    };
    assert_eq!(rejected(&p), Issue::Alias);
    let mut p = base();
    p.functions[0].blocks[0].ops[5] = Op::Drop { owner: 0 };
    assert_eq!(rejected(&p), Issue::OwnerNotLive);
    let mut p = base();
    p.functions[0].locals[4] = owner(1, true);
    assert_eq!(rejected(&p), Issue::InvalidReturn);
    let mut p = base();
    p.functions[1].returns = fresh();
    assert_eq!(rejected(&p), Issue::InvalidOrigin);

    let mut p = base();
    p.functions[1].locals.push(owner(0, false));
    p.functions[1].params.push(1);
    p.functions[1].blocks[0].ops.push(Op::Drop { owner: 1 });
    p.functions[0].blocks[0].ops[4] = Op::Call {
        callee: 1,
        args: vec![CallArg::Take(0), CallArg::Take(0)],
        dest: CallDest::Owner(4),
    };
    assert_eq!(rejected(&p), Issue::Alias);
    let mut p = base();
    p.functions[1].locals.push(owner(0, false));
    p.functions[1].params.push(1);
    p.functions[0].blocks[0].ops[4] = Op::Call {
        callee: 1,
        args: vec![CallArg::Take(0), CallArg::Take(1)],
        dest: CallDest::Owner(4),
    };
    p.functions[0].blocks[0].ops.remove(5);
    assert_eq!(rejected(&p), Issue::OutstandingOwner);
    p.functions[1].blocks[0].ops.push(Op::Drop { owner: 1 });
    assert_eq!(check_module(&p).unwrap().peak_owners, 4);
}

#[test]
fn relation_metadata_and_legacy_owner_exit_checked_even_when_dead() {
    let mut p = base();
    let ReturnRelation::Owner(rel) = &mut p.functions[1].returns else {
        panic!()
    };
    rel.states[0].capacity = CapacityTerm::Literal(65);
    assert_eq!(rejected(&p), Issue::InvalidRelation);
    let mut p = base();
    let ReturnRelation::Owner(rel) = &mut p.functions[1].returns else {
        panic!()
    };
    rel.states[0].prefix = PrefixTerm::Literal(vec![CopyTerm::Literal(Value::U16(7))]);
    assert_eq!(rejected(&p), Issue::InvalidValue);
    let mut p = base();
    let ReturnRelation::Owner(rel) = &mut p.functions[1].returns else {
        panic!()
    };
    rel.states[0].prefix = PrefixTerm::Append {
        owner_param: 0,
        value: CopyTerm::Param(0),
    };
    assert_eq!(rejected(&p), Issue::WrongType);
    let p = SequenceProgram {
        shapes: vec![Ty::U8],
        locals: vec![owner(0, true)],
        entry: 0,
        blocks: vec![
            block(vec![], Exit::Return(None)),
            block(vec![], Exit::ReturnOwner(0)),
        ],
        result: None,
    };
    assert_eq!(
        check(&p).unwrap_err().issue,
        Issue::UnsupportedOwnerTransfer
    );
}
