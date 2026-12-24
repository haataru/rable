use rable_logic::{ResourceProofError, verify_resource_program};
use rable_mir::BinOp;
use rable_mir::resource_program::{
    CallArg, CallDest, ContractExpr as C, ContractKind as K, LocalKind as L, Operand as V,
    ParamMode as P, ResourceBlock, ResourceExit as X, ResourceFunction, ResourceLocal,
    ResourceOp as O, ResourceParam, ResourceProgram, ResultMode as R, ReturnOrigin,
    ScalarType as T, Snapshot as S,
};
use rable_semantics::byte_vec::Value;
use rable_semantics::resource_reference::{Completion, ReserveResponse, run};

fn op_local(kind: L, mutable: bool) -> ResourceLocal {
    ResourceLocal { kind, mutable }
}
fn scalar(ty: T) -> ResourceLocal {
    op_local(L::Scalar(ty), false)
}
fn owner(mutable: bool) -> ResourceLocal {
    op_local(L::Owner, mutable)
}
fn param(local: usize, mode: P) -> ResourceParam {
    ResourceParam { local, mode }
}
fn block(ops: Vec<O>, exit: X) -> ResourceBlock {
    ResourceBlock { ops, exit }
}
fn function(
    name: &str,
    params: Vec<ResourceParam>,
    locals: Vec<ResourceLocal>,
    result: R,
    origin: Option<ReturnOrigin>,
    blocks: Vec<ResourceBlock>,
) -> ResourceFunction {
    ResourceFunction {
        name: name.into(),
        params,
        locals,
        result,
        return_origin: origin,
        entry: 0,
        blocks,
        requires: vec![],
        ensures: vec![],
    }
}
fn expr(ty: T, kind: K) -> C {
    C { ty, kind }
}
fn n(x: u64) -> C {
    expr(T::U64, K::U64(x))
}
fn byte(x: u8) -> C {
    expr(T::U8, K::U8(x))
}
fn bool_(x: bool) -> C {
    expr(T::Bool, K::Bool(x))
}
fn len(s: S) -> C {
    expr(T::U64, K::Len(s))
}
fn cap(s: S) -> C {
    expr(T::U64, K::Cap(s))
}
fn at(s: S, i: C) -> C {
    expr(
        T::U8,
        K::At {
            owner: s,
            index: Box::new(i),
        },
    )
}
fn result(ty: T) -> C {
    expr(ty, K::ResultScalar)
}
fn input(ty: T, id: usize) -> C {
    expr(ty, K::Scalar(id))
}
fn bin(ty: T, op: BinOp, left: C, right: C) -> C {
    expr(
        ty,
        K::Binary {
            op,
            left: Box::new(left),
            right: Box::new(right),
        },
    )
}
fn eq(a: C, b: C) -> C {
    bin(T::Bool, BinOp::Eq, a, b)
}
fn le(a: C, b: C) -> C {
    bin(T::Bool, BinOp::Le, a, b)
}
fn lt(a: C, b: C) -> C {
    bin(T::Bool, BinOp::Lt, a, b)
}
fn and(a: C, b: C) -> C {
    bin(T::Bool, BinOp::And, a, b)
}
fn or(a: C, b: C) -> C {
    bin(T::Bool, BinOp::Or, a, b)
}
fn not(a: C) -> C {
    expr(T::Bool, K::Not(Box::new(a)))
}
fn same_prefix(current: S, old: S) -> C {
    let i = || expr(T::U64, K::Binder(0));
    expr(
        T::Bool,
        K::Forall {
            binder: 0,
            lo: Box::new(n(0)),
            hi: Box::new(len(old)),
            body: Box::new(eq(at(current, i()), at(old, i()))),
        },
    )
}
fn call(callee: usize, args: Vec<CallArg>, dest: CallDest) -> O {
    O::Call { callee, args, dest }
}

fn factory() -> ResourceFunction {
    let mut f = function(
        "make",
        vec![],
        vec![owner(false)],
        R::Owner,
        Some(ReturnOrigin::Fresh),
        vec![block(vec![O::Empty { owner: 0 }], X::ReturnOwner(0))],
    );
    f.ensures = vec![eq(len(S::Result), n(0)), eq(cap(S::Result), n(0))];
    f
}
fn transfer() -> ResourceFunction {
    let mut f = function(
        "pass",
        vec![param(0, P::Take)],
        vec![owner(false), owner(false)],
        R::Owner,
        Some(ReturnOrigin::TransferParam(0)),
        vec![block(
            vec![O::Move { source: 0, dest: 1 }],
            X::ReturnOwner(1),
        )],
    );
    f.ensures = vec![
        eq(len(S::Result), len(S::Old(0))),
        eq(cap(S::Result), cap(S::Old(0))),
        same_prefix(S::Result, S::Old(0)),
    ];
    f
}
fn reserve() -> ResourceFunction {
    let mut f = function(
        "reserve",
        vec![param(0, P::Mut), param(1, P::Scalar(T::U64))],
        vec![
            op_local(L::Exclusive, false),
            scalar(T::U64),
            scalar(T::Bool),
        ],
        R::Scalar(T::Bool),
        None,
        vec![block(
            vec![O::ReserveTo {
                owner: 0,
                capacity: V::Local(1),
                success: 2,
            }],
            X::ReturnScalar(V::Local(2)),
        )],
    );
    let target = || input(T::U64, 1);
    let status = || result(T::Bool);
    let old_cap = || cap(S::Old(0));
    let current_cap = || cap(S::Current(0));
    let no_growth = || le(target(), old_cap());
    f.requires = vec![le(target(), n(64))];
    f.ensures = vec![
        eq(len(S::Current(0)), len(S::Old(0))),
        same_prefix(S::Current(0), S::Old(0)),
        or(not(no_growth()), status()),
        or(not(no_growth()), eq(current_cap(), old_cap())),
        or(status(), eq(current_cap(), old_cap())),
        or(
            not(and(status(), lt(old_cap(), target()))),
            eq(current_cap(), target()),
        ),
    ];
    f
}
fn append() -> ResourceFunction {
    let mut f = function(
        "append",
        vec![param(0, P::Mut), param(1, P::Scalar(T::U8))],
        vec![
            op_local(L::Exclusive, false),
            scalar(T::U8),
            scalar(T::Bool),
        ],
        R::Scalar(T::Bool),
        None,
        vec![block(
            vec![O::Push {
                owner: 0,
                byte: V::Local(1),
                success: 2,
            }],
            X::ReturnScalar(V::Local(2)),
        )],
    );
    let status = || result(T::Bool);
    f.ensures = vec![
        eq(status(), lt(len(S::Old(0)), cap(S::Old(0)))),
        eq(cap(S::Current(0)), cap(S::Old(0))),
        or(
            and(
                status(),
                eq(
                    len(S::Current(0)),
                    bin(T::U64, BinOp::Add, len(S::Old(0)), n(1)),
                ),
            ),
            and(not(status()), eq(len(S::Current(0)), len(S::Old(0)))),
        ),
        same_prefix(S::Current(0), S::Old(0)),
        or(
            not(status()),
            eq(at(S::Current(0), len(S::Old(0))), input(T::U8, 1)),
        ),
    ];
    f
}
fn alias_inspector() -> ResourceFunction {
    let mut f = function(
        "alias_inspector",
        vec![param(0, P::Share), param(1, P::Share)],
        vec![
            op_local(L::Shared, false),
            op_local(L::Shared, false),
            scalar(T::U64),
        ],
        R::Scalar(T::U64),
        None,
        vec![block(
            vec![O::Len { owner: 0, dest: 2 }],
            X::ReturnScalar(V::Local(2)),
        )],
    );
    f.requires = vec![eq(len(S::Current(0)), len(S::Current(1)))];
    f.ensures = vec![eq(result(T::U64), len(S::Current(1)))];
    f
}
fn positive() -> ResourceProgram {
    let mut main = function(
        "main",
        vec![],
        vec![
            owner(true),
            owner(true),
            scalar(T::Bool),
            scalar(T::Bool),
            owner(false),
            scalar(T::U64),
            scalar(T::U64),
            scalar(T::Bool),
            scalar(T::Bool),
            scalar(T::Bool),
            op_local(L::Scalar(T::Bool), true),
            scalar(T::Bool),
        ],
        R::Scalar(T::Bool),
        None,
        vec![
            block(
                vec![
                    O::Empty { owner: 0 },
                    call(1, vec![], CallDest::Owner(1)),
                    call(
                        3,
                        vec![CallArg::Mut(1), CallArg::Scalar(V::U64(1))],
                        CallDest::Scalar(2),
                    ),
                    call(
                        4,
                        vec![CallArg::Mut(1), CallArg::Scalar(V::U8(77))],
                        CallDest::Scalar(3),
                    ),
                    call(2, vec![CallArg::Take(1)], CallDest::Owner(4)),
                    call(
                        5,
                        vec![CallArg::Share(4), CallArg::Share(4)],
                        CallDest::Scalar(5),
                    ),
                    O::Len { owner: 0, dest: 6 },
                    O::Binary {
                        dest: 7,
                        op: BinOp::Eq,
                        left: V::Local(2),
                        right: V::Local(3),
                    },
                    O::Binary {
                        dest: 8,
                        op: BinOp::Eq,
                        left: V::Local(6),
                        right: V::U64(0),
                    },
                    O::Binary {
                        dest: 9,
                        op: BinOp::And,
                        left: V::Local(7),
                        right: V::Local(8),
                    },
                ],
                X::Branch {
                    condition: V::Local(3),
                    then_block: 1,
                    else_block: 2,
                },
            ),
            block(
                vec![O::Binary {
                    dest: 10,
                    op: BinOp::Eq,
                    left: V::Local(5),
                    right: V::U64(1),
                }],
                X::Goto(3),
            ),
            block(
                vec![O::Binary {
                    dest: 10,
                    op: BinOp::Eq,
                    left: V::Local(5),
                    right: V::U64(0),
                }],
                X::Goto(3),
            ),
            block(
                vec![
                    O::Binary {
                        dest: 11,
                        op: BinOp::And,
                        left: V::Local(9),
                        right: V::Local(10),
                    },
                    O::Drop { owner: 4 },
                    O::Drop { owner: 0 },
                ],
                X::ReturnScalar(V::Local(11)),
            ),
        ],
    );
    main.ensures = vec![result(T::Bool)];
    ResourceProgram {
        functions: vec![
            main,
            factory(),
            transfer(),
            reserve(),
            append(),
            alias_inspector(),
        ],
        entry: 0,
    }
}

#[test]
fn compositional_call_contracts_preserve_peer_alias_and_conditional_status() {
    let p = positive();
    let proof = verify_resource_program(&p).unwrap();
    assert_eq!(proof.program(), &p);
    assert_eq!(proof.bounds()[0].peak_owners, 2);
    assert!(proof.proof_queries() > 0);
    for response in [ReserveResponse::Available, ReserveResponse::Denied] {
        let report = run(&p, &[response], 65536).unwrap();
        assert_eq!(report.completion, Completion::Returned(Value::Bool(true)));
    }
}

#[test]
fn weak_mutation_summary_cannot_preserve_stale_caller_facts() {
    let mut p = positive();
    p.functions[4].ensures.clear();
    assert!(matches!(
        verify_resource_program(&p),
        Err(ResourceProofError::Unknown { function: 0, .. })
    ));
    // Reference still returns true: the modular proof correctly cannot
    // use a stronger unstated summary merely from these samples.
    assert_eq!(
        run(&p, &[ReserveResponse::Available], 65536)
            .unwrap()
            .completion,
        Completion::Returned(Value::Bool(true))
    );
}

#[test]
fn body_checked_universally_not_only_for_closed_shared_alias_use() {
    let mut p = positive();
    p.functions[5].requires.clear();
    assert!(matches!(
        verify_resource_program(&p),
        Err(ResourceProofError::Unknown { function: 5, .. })
    ));
    assert_eq!(
        run(&p, &[ReserveResponse::Available], 65536)
            .unwrap()
            .completion,
        Completion::Returned(Value::Bool(true))
    );
}

#[test]
fn reserve_denial_and_outside_profile_success_cannot_be_fabricated() {
    let mut p = positive();
    p.functions[3].ensures.push(result(T::Bool));
    assert!(matches!(
        verify_resource_program(&p),
        Err(ResourceProofError::Unknown { function: 3, .. })
    ));
    let mut p = positive();
    p.functions[3].blocks[0].ops[0] = O::ReserveTo {
        owner: 0,
        capacity: V::U64(65),
        success: 2,
    };
    let Err(ResourceProofError::Unknown {
        function: 3,
        obligation,
    }) = verify_resource_program(&p)
    else {
        panic!("wrong result")
    };
    assert!(obligation.contains("proof-domain bound"), "{obligation}");
}

#[test]
fn initialized_prefix_not_capacity_and_guarded_quantifier_definedness() {
    let mut f = factory();
    // An empty owner's prefix has no readable byte despite the finite
    // symbolic envelope in the proof.
    f.ensures.push(or(
        eq(len(S::Result), n(0)),
        eq(at(S::Result, n(0)), byte(9)),
    ));
    let mut p = positive();
    p.functions[1] = f.clone();
    assert!(verify_resource_program(&p).is_ok());
    p.functions[1]
        .ensures
        .push(eq(at(S::Result, n(0)), byte(9)));
    assert!(matches!(
        verify_resource_program(&p),
        Err(ResourceProofError::Unknown { function: 1, .. })
    ));
    f.ensures.push(expr(
        T::Bool,
        K::Forall {
            binder: 0,
            lo: Box::new(n(1)),
            hi: Box::new(n(0)),
            body: Box::new(bool_(true)),
        },
    ));
    p.functions[1] = f;
    let Err(ResourceProofError::Unknown {
        function: 1,
        obligation,
    }) = verify_resource_program(&p)
    else {
        panic!("wrong result")
    };
    assert!(obligation.contains("definedness"), "{obligation}");
}

#[test]
fn wrong_resource_origin_and_leak_never_bypass_structure() {
    let mut p = positive();
    p.functions[2].return_origin = Some(ReturnOrigin::Fresh);
    assert!(matches!(
        verify_resource_program(&p),
        Err(ResourceProofError::Structural(_))
    ));
    let mut p = positive();
    p.functions[0].blocks[3].ops.pop();
    assert!(matches!(
        verify_resource_program(&p),
        Err(ResourceProofError::Structural(_))
    ));
}

#[test]
fn executable_checked_width_not_mathematical_contract_wrap() {
    let f = function(
        "main",
        vec![],
        vec![scalar(T::U8)],
        R::Scalar(T::U8),
        None,
        vec![block(
            vec![O::Binary {
                dest: 0,
                op: BinOp::Add,
                left: V::U8(255),
                right: V::U8(1),
            }],
            X::ReturnScalar(V::Local(0)),
        )],
    );
    let p = ResourceProgram {
        functions: vec![f],
        entry: 0,
    };
    let Err(ResourceProofError::Unknown {
        function: 0,
        obligation,
    }) = verify_resource_program(&p)
    else {
        panic!("wrong result")
    };
    assert!(obligation.contains("width"), "{obligation}");
}
