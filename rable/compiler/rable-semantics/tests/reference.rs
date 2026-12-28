use rable_mir::{
    BasicBlock, BinOp, CheckKind, Expr, ExprKind as E, Function, Local, Place, Program, Span,
    Statement, Terminator, Ty,
};
use rable_semantics::{MeteredOutcome, Outcome, Value, execute, execute_metered};
fn e(ty: Ty, kind: E) -> Expr {
    Expr { ty, kind }
}
fn int(n: i128) -> Expr {
    e(Ty::I64, E::Int(n))
}
fn uint(n: i128) -> Expr {
    e(Ty::U64, E::Int(n))
}
fn b(p: bool) -> Expr {
    e(Ty::Bool, E::Bool(p))
}
fn loc(id: usize) -> Expr {
    e(Ty::I64, E::Local(id))
}
fn op(ty: Ty, o: BinOp, x: Expr, y: Expr) -> Expr {
    e(ty, E::Binary(o, Box::new(x), Box::new(y)))
}
fn local(name: &str, ty: Ty) -> Local {
    Local {
        name: name.into(),
        ty,
        mutable: true,
    }
}
fn block(t: Terminator) -> BasicBlock {
    BasicBlock {
        statements: vec![],
        terminator: t,
        invariants: vec![],
        decreases: None,
    }
}
fn fun(out: Expr) -> Function {
    Function {
        name: "run".into(),
        locals: vec![],
        params: vec![],
        ret: out.ty.clone(),
        entry: 0,
        blocks: vec![block(Terminator::Return(out))],
        requires: vec![],
        ensures: vec![],
        total: false,
        verified: false,
    }
}
fn run(f: Function, args: &[Value], fuel: u64) -> Outcome {
    execute(&Program { functions: vec![f] }, "run", args, fuel)
}
fn trapped(out: Outcome, s: &str) {
    match out {
        Outcome::Trapped(e) => assert!(e.contains(s), "{e:?}"),
        o => panic!("{o:?}"),
    }
}

#[test]
fn loop_checks_and_fuel_are_distinct() {
    let mut f = fun(loc(0));
    f.locals.push(local("n", Ty::I64));
    f.params = vec![0];
    f.blocks = vec![
        block(Terminator::Branch {
            condition: op(Ty::Bool, BinOp::Gt, loc(0), int(0)),
            then_block: 1,
            else_block: 2,
        }),
        block(Terminator::Goto(0)),
        block(Terminator::Return(loc(0))),
    ];
    f.blocks[0]
        .invariants
        .push(op(Ty::Bool, BinOp::Ge, loc(0), int(0)));
    f.blocks[1].statements.push(Statement::Assign {
        place: Place::Local(0),
        value: op(Ty::I64, BinOp::Sub, loc(0), int(1)),
    });
    assert_eq!(
        run(f.clone(), &[Value::I64(4)], 200),
        Outcome::Returned(Value::I64(0))
    );
    assert_eq!(run(f.clone(), &[Value::I64(4)], 4), Outcome::StepLimit);
    trapped(run(f, &[Value::I64(-1)], 200), "invariant");
}
#[test]
fn snapshots_are_values_not_aliases() {
    let a = Ty::Array(Box::new(Ty::I64), 2);
    let at = |base| {
        e(
            Ty::I64,
            E::Index(Box::new(e(a.clone(), base)), Box::new(int(1))),
        )
    };
    let mut f = fun(at(E::Local(0)));
    f.locals.push(local("array", a.clone()));
    f.params = vec![0];
    f.blocks[0].statements.push(Statement::Assign {
        place: Place::Index {
            local: 0,
            index: int(1),
        },
        value: int(10),
    });
    f.ensures.push(op(
        Ty::Bool,
        BinOp::Eq,
        e(Ty::I64, E::Result),
        op(Ty::I64, BinOp::Add, at(E::Old(0)), int(1)),
    ));
    let arr = |x| Value::Array(vec![Value::I64(-1), Value::I64(x)]);
    assert_eq!(
        run(f.clone(), &[arr(9)], 100),
        Outcome::Returned(Value::I64(10))
    );
    trapped(run(f, &[arr(10)], 100), "postcondition");
}
#[test]
fn exact_spec_arithmetic_and_checked_runtime() {
    let max = uint(u64::MAX.into());
    let square = op(Ty::U64, BinOp::Mul, max.clone(), max.clone()); // > i128::MAX
    let mut f = fun(uint(1));
    f.requires
        .push(op(Ty::Bool, BinOp::Gt, square.clone(), max));
    let fits = e(
        Ty::Bool,
        E::Fits {
            ty: Ty::U64,
            value: Box::new(square.clone()),
        },
    );
    f.ensures
        .push(e(Ty::Bool, E::Unary(rable_mir::UnOp::Not, Box::new(fits))));
    assert_eq!(run(f, &[], 100), Outcome::Returned(Value::U64(1)));
    trapped(run(fun(square), &[], 100), "overflow");
    trapped(
        run(
            fun(op(Ty::I64, BinOp::Rem, int(i64::MIN.into()), int(-1))),
            &[],
            50,
        ),
        "overflow",
    );
    assert_eq!(
        run(fun(op(Ty::I64, BinOp::Rem, int(-7), int(3))), &[], 50),
        Outcome::Returned(Value::I64(-1))
    );
}
#[test]
fn lazy_contracts_and_quantifier_shadowing() {
    let div_zero_eq = op(
        Ty::Bool,
        BinOp::Eq,
        op(Ty::I64, BinOp::Div, int(1), int(0)),
        int(2),
    );
    let mut f = fun(loc(0));
    f.params.push(0);
    f.locals.push(local("i", Ty::I64));
    let forall = e(
        Ty::Bool,
        E::Quantifier {
            universal: true,
            local: 0,
            lower: Box::new(int(0)),
            upper: Box::new(int(4)),
            body: Box::new(op(Ty::Bool, BinOp::Lt, loc(0), int(4))),
        },
    );
    f.requires = vec![op(Ty::Bool, BinOp::Or, b(true), div_zero_eq), forall];
    assert_eq!(
        run(f.clone(), &[Value::I64(42)], 100),
        Outcome::Returned(Value::I64(42))
    );
    assert_eq!(run(f, &[Value::I64(42)], 2), Outcome::StepLimit);
}
#[test]
fn missing_return_or_ill_typed_input_is_not_success() {
    let mut f = fun(loc(0));
    f.locals.push(local("n", Ty::I64));
    trapped(run(f.clone(), &[], 100), "uninitialized");
    f.params.push(0);
    trapped(run(f.clone(), &[Value::U64(0)], 100), "argument");
    f.blocks[0].terminator = Terminator::Goto(99);
    trapped(run(f.clone(), &[Value::I64(0)], 100), "block");
}
#[test]
fn failed_precondition_precedes_body() {
    let mut f = fun(int(1));
    f.requires.push(b(false));
    f.blocks[0].statements.push(Statement::Check {
        id: 9,
        kind: CheckKind::Bounds,
        predicate: b(false),
        span: Span::default(),
    });
    trapped(run(f.clone(), &[], 100), "precondition");
    f.requires.clear();
    trapped(run(f, &[], 100), "bounds check #9");
}
#[test]
fn invalid_indices_never_wrap() {
    let a = e(Ty::Array(Box::new(Ty::I64), 1), E::Array(vec![int(3)]));
    for n in [-1, 1] {
        trapped(
            run(
                fun(e(Ty::I64, E::Index(Box::new(a.clone()), Box::new(int(n))))),
                &[],
                100,
            ),
            "index",
        );
    }
}

#[test]
fn arithmetic_matches_checked_rust_across_machine_edges() {
    // One MIR function per operator and signedness; compare many concrete
    // arguments, including both division corner cases, to Rust's checked ops.
    for o in [BinOp::Add, BinOp::Sub, BinOp::Mul, BinOp::Div, BinOp::Rem] {
        let signed = [
            i64::MIN,
            i64::MIN + 1,
            -2,
            -1,
            0,
            1,
            2,
            i64::MAX - 1,
            i64::MAX,
        ];
        let unsigned = [0, 1, 2, u64::MAX / 2, u64::MAX - 1, u64::MAX];
        let f = |ty: &Ty| {
            let mut f = fun(op(
                ty.clone(),
                o,
                e(ty.clone(), E::Local(0)),
                e(ty.clone(), E::Local(1)),
            ));
            f.locals = vec![local("a", ty.clone()), local("b", ty.clone())];
            f.params = vec![0, 1];
            f
        };
        let signed_program = Program {
            functions: vec![f(&Ty::I64)],
        };
        for a in signed {
            for b in signed {
                let want = match o {
                    BinOp::Add => a.checked_add(b),
                    BinOp::Sub => a.checked_sub(b),
                    BinOp::Mul => a.checked_mul(b),
                    BinOp::Div => a.checked_div(b),
                    BinOp::Rem => a.checked_rem(b),
                    _ => unreachable!(),
                };
                let got = execute(&signed_program, "run", &[Value::I64(a), Value::I64(b)], 20);
                match want {
                    Some(n) => assert_eq!(got, Outcome::Returned(Value::I64(n))),
                    None => assert!(matches!(got, Outcome::Trapped(_))),
                }
            }
        }
        let unsigned_program = Program {
            functions: vec![f(&Ty::U64)],
        };
        for a in unsigned {
            for b in unsigned {
                let want = match o {
                    BinOp::Add => a.checked_add(b),
                    BinOp::Sub => a.checked_sub(b),
                    BinOp::Mul => a.checked_mul(b),
                    BinOp::Div => a.checked_div(b),
                    BinOp::Rem => a.checked_rem(b),
                    _ => unreachable!(),
                };
                let got = execute(
                    &unsigned_program,
                    "run",
                    &[Value::U64(a), Value::U64(b)],
                    20,
                );
                match want {
                    Some(n) => assert_eq!(got, Outcome::Returned(Value::U64(n))),
                    None => assert!(matches!(got, Outcome::Trapped(_))),
                }
            }
        }
    }
}

#[test]
fn existential_and_empty_ranges_follow_half_open_rules() {
    let a = |universal, lo, hi| {
        e(
            Ty::Bool,
            E::Quantifier {
                universal,
                local: 0,
                lower: Box::new(int(lo)),
                upper: Box::new(int(hi)),
                body: Box::new(op(Ty::Bool, BinOp::Eq, loc(0), int(2))),
            },
        )
    };
    for (universal, lo, hi, want) in [
        (true, 1, 1, true),
        (false, 1, 1, false),
        (true, 3, 2, true),
        (false, 0, 2, false),
        (false, 0, 3, true),
        (true, 2, 3, true),
        (true, 2, 4, false),
    ] {
        let mut f = fun(int(1));
        f.locals.push(local("binder", Ty::I64));
        f.requires.push(a(universal, lo, hi));
        let got = run(f, &[], 100);
        assert_eq!(matches!(got, Outcome::Returned(Value::I64(1))), want);
    }
}

fn calls_fixture() -> Program {
    let mut inc = fun(op(Ty::I64, BinOp::Add, loc(0), int(1)));
    inc.name = "inc".into();
    inc.total = true;
    inc.locals = vec![local("n", Ty::I64)];
    inc.params = vec![0];
    inc.locals[0].mutable = false;
    inc.requires = vec![op(Ty::Bool, BinOp::Lt, loc(0), int(i64::MAX.into()))];
    inc.ensures = vec![op(
        Ty::Bool,
        BinOp::Eq,
        e(Ty::I64, E::Result),
        op(Ty::I64, BinOp::Add, e(Ty::I64, E::Old(0)), int(1)),
    )];
    let mut twice = fun(loc(2));
    twice.name = "twice".into();
    twice.total = true;
    twice.locals = vec![
        local("n", Ty::I64),
        local("inner", Ty::I64),
        local("outer", Ty::I64),
    ];
    twice.params = vec![0];
    twice.locals[0].mutable = false;
    twice.blocks[0].statements = vec![
        Statement::Call {
            dest: 1,
            function: "inc".into(),
            args: vec![loc(0)],
        },
        Statement::Call {
            dest: 2,
            function: "inc".into(),
            args: vec![loc(1)],
        },
    ];
    let mut entry = fun(loc(1));
    entry.locals = vec![local("input", Ty::I64), local("out", Ty::I64)];
    entry.params = vec![0];
    entry.blocks[0].statements = vec![Statement::Call {
        dest: 1,
        function: "twice".into(),
        args: vec![loc(0)],
    }];
    Program {
        functions: vec![inc, twice, entry],
    }
}
#[test]
fn nested_calls_have_fresh_frames_and_shared_fuel() {
    let p = calls_fixture();
    assert_eq!(
        execute(&p, "run", &[Value::I64(40)], 500),
        Outcome::Returned(Value::I64(42))
    );
    assert_eq!(
        execute(&p, "run", &[Value::I64(10)], 10),
        Outcome::StepLimit
    );
    // Each inc can complete within 25 ticks, but caller+two callees cannot.
    assert_eq!(
        execute(&p, "inc", &[Value::I64(10)], 25),
        Outcome::Returned(Value::I64(11))
    );
    assert_eq!(
        execute(&p, "run", &[Value::I64(10)], 25),
        Outcome::StepLimit
    );
    trapped(
        execute(&p, "run", &[Value::I64(i64::MAX - 1)], 500),
        "call twice at block 0 statement 0: call inc at block 0 statement 1: precondition false",
    );
}
#[test]
fn nested_postcondition_failures_preserve_site() {
    let mut p = calls_fixture();
    p.functions[0].ensures = vec![b(false)];
    trapped(
        execute(&p, "run", &[Value::I64(0)], 500),
        "call twice at block 0 statement 0: call inc at block 0 statement 0: postcondition false",
    );
}
#[test]
fn unsupported_call_graph_is_rejected_even_on_unreachable_path() {
    let mut p = calls_fixture();
    let mut cyclic = p.clone();
    cyclic.functions[0]
        .blocks
        .push(block(Terminator::Unreachable));
    cyclic.functions[0].locals.push(local("temp", Ty::I64));
    cyclic.functions[0].blocks[1]
        .statements
        .push(Statement::Call {
            dest: 1,
            function: "twice".into(),
            args: vec![loc(0)],
        });
    trapped(
        execute(&cyclic, "run", &[Value::I64(0)], 500),
        "recursive call graph",
    );
    p.functions[0].total = false;
    trapped(
        execute(&p, "run", &[Value::I64(0)], 500),
        "unsupported callee",
    );
    p.functions[0].total = true;
    p.functions[0].blocks[0].statements.push(Statement::Assign {
        place: Place::Local(0),
        value: int(12),
    });
    trapped(
        execute(&p, "run", &[Value::I64(0)], 500),
        "assignment to callee parameter",
    );
}

#[test]
fn deeply_acyclic_graph_has_an_explicit_resource_limit() {
    let n = 130;
    let functions = (0..n)
        .map(|i| {
            let mut f = fun(int(0));
            f.name = format!("f{i}");
            f.total = true;
            if i + 1 < n {
                f.locals.push(local("result", Ty::I64));
                f.blocks[0].statements.push(Statement::Call {
                    dest: 0,
                    function: format!("f{}", i + 1),
                    args: vec![],
                });
                f.blocks[0].terminator = Terminator::Return(loc(0));
            }
            f
        })
        .collect();
    let p = Program { functions };
    assert_eq!(execute(&p, "f0", &[], 10000), Outcome::StepLimit);
    assert_eq!(
        execute(&p, "f2", &[], 10000),
        Outcome::Returned(Value::I64(0))
    );
    // Exactly 128 block entries/returns and 127 call statements.
    // Debug trace temporaries must not turn either explicit limit into a
    // host stack abort or alter how much original MIR fuel is consumed.
    assert_eq!(
        execute_metered(&p, "f1", &[], 10_000),
        MeteredOutcome::StepLimit
    );
    assert_eq!(
        execute_metered(&p, "f2", &[], 383),
        MeteredOutcome::Returned {
            value: Value::I64(0),
            used_fuel: 383
        }
    );
    assert_eq!(
        execute_metered(&p, "f2", &[], 382),
        MeteredOutcome::StepLimit
    );
}

fn array_call_fixture() -> Program {
    let a = Ty::Array(Box::new(Ty::I64), 3);
    let empty = Ty::Array(Box::new(Ty::Bool), 0);
    let array = |kind| e(a.clone(), kind);
    let index = |array_kind, n| {
        e(
            Ty::I64,
            E::Index(Box::new(array(array_kind)), Box::new(int(n))),
        )
    };
    let mut helper = fun(op(Ty::I64, BinOp::Add, index(E::Local(3), 1), loc(1)));
    helper.name = "array_helper".into();
    helper.total = true;
    helper.params = vec![0, 1, 2];
    helper.locals = vec![
        local("data", a.clone()),
        local("bias", Ty::I64),
        local("empty", empty.clone()),
        local("copy", a.clone()),
    ];
    for id in &helper.params {
        helper.locals[*id].mutable = false;
    }
    helper.requires = vec![op(
        Ty::Bool,
        BinOp::Le,
        index(E::Local(0), 0),
        index(E::Local(0), 1),
    )];
    helper.ensures = vec![
        op(
            Ty::Bool,
            BinOp::Eq,
            index(E::Local(0), 1),
            index(E::Old(0), 1),
        ),
        op(
            Ty::Bool,
            BinOp::Eq,
            e(Ty::U64, E::Len(Box::new(e(empty.clone(), E::Old(2))))),
            uint(0),
        ),
        op(
            Ty::Bool,
            BinOp::Eq,
            e(Ty::I64, E::Result),
            op(Ty::I64, BinOp::Add, index(E::Old(0), 1), int(8)),
        ),
    ];
    helper.blocks[0].statements = vec![
        Statement::Assign {
            place: Place::Local(3),
            value: array(E::Local(0)),
        },
        Statement::Assign {
            place: Place::Index {
                local: 3,
                index: int(1),
            },
            value: op(Ty::I64, BinOp::Add, index(E::Local(3), 1), int(3)),
        },
    ];
    let mut entry = fun(op(Ty::I64, BinOp::Add, loc(1), index(E::Local(0), 1)));
    entry.locals = vec![local("caller_array", a.clone()), local("out", Ty::I64)];
    entry.params = vec![0];
    entry.blocks[0].statements = vec![Statement::Call {
        dest: 1,
        function: "array_helper".into(),
        args: vec![array(E::Local(0)), int(5), e(empty, E::Array(vec![]))],
    }];
    Program {
        functions: vec![helper, entry],
    }
}
#[test]
fn copied_array_call_preserves_parameter_snapshot_and_caller() {
    let p = array_call_fixture();
    let data = Value::Array(vec![Value::I64(10), Value::I64(17), Value::I64(22)]);
    // helper local copy is modified, but parameter, old snapshot and
    // caller's original array still have element 17. Result = (17+3+5)+17.
    assert_eq!(
        execute(&p, "run", &[data], 1000),
        Outcome::Returned(Value::I64(42))
    );
    let unsorted = Value::Array(vec![Value::I64(18), Value::I64(17), Value::I64(22)]);
    trapped(
        execute(&p, "run", &[unsorted], 1000),
        "call array_helper at block 0 statement 0: precondition false",
    );
}
#[test]
fn array_abi_is_checked_even_if_call_does_not_execute() {
    let valid = array_call_fixture();
    let data = Value::Array(vec![Value::I64(10), Value::I64(17), Value::I64(22)]);
    let run = |p: &Program| execute(p, "run", std::slice::from_ref(&data), 1000);
    let mut wrong = valid.clone();
    if let Statement::Call { args, .. } = &mut wrong.functions[1].blocks[0].statements[0] {
        // This is a well-typed two-element value but not the callee's
        // required three-element array, independently of local retyping.
        args[0] = e(
            Ty::Array(Box::new(Ty::I64), 2),
            E::Array(vec![int(10), int(17)]),
        );
    }
    trapped(run(&wrong), "call argument type mismatch");
    let mut write = valid.clone();
    write.functions[0].blocks[0]
        .statements
        .push(Statement::Assign {
            place: Place::Index {
                local: 0,
                index: int(0),
            },
            value: int(0),
        });
    trapped(run(&write), "assignment to callee parameter");
    let mut mutable = valid.clone();
    mutable.functions[0].locals[0].mutable = true;
    trapped(run(&mutable), "callee parameter must be immutable");
    let mut bad_arg = valid;
    if let Statement::Call { args, .. } = &mut bad_arg.functions[1].blocks[0].statements[0] {
        // Exact annotated type but wrong shape: annotation scan rejects it.
        args[0].kind = E::Array(vec![int(1)]);
    }
    trapped(run(&bad_arg), "expression type mismatch");
}

#[test]
fn flat_array_abi_word_limit_includes_scalar_words() {
    fn fixture(types: Vec<Ty>) -> Program {
        fn zero(ty: &Ty) -> Expr {
            match ty {
                Ty::I64 => int(0),
                Ty::U64 => uint(0),
                Ty::Bool => b(false),
                Ty::Array(elem, n) => {
                    e(ty.clone(), E::Array((0..*n).map(|_| zero(elem)).collect()))
                }
                _ => unreachable!(),
            }
        }
        let mut f = fun(int(0));
        f.name = "abi".into();
        f.total = true;
        f.locals = types
            .iter()
            .map(|t| Local {
                name: "param".into(),
                ty: t.clone(),
                mutable: false,
            })
            .collect();
        f.params = (0..types.len()).collect();
        let mut caller = fun(loc(0));
        caller.locals.push(local("result", Ty::I64));
        caller.blocks[0].statements.push(Statement::Call {
            dest: 0,
            function: "abi".into(),
            args: types.iter().map(zero).collect(),
        });
        Program {
            functions: vec![f, caller],
        }
    }
    let arr = |n| Ty::Array(Box::new(Ty::U64), n);
    assert_eq!(
        execute(
            &fixture(vec![arr(16), arr(15), arr(0), Ty::Bool]),
            "run",
            &[],
            1000
        ),
        Outcome::Returned(Value::I64(0))
    );
    trapped(
        execute(&fixture(vec![arr(16), arr(16), Ty::Bool]), "run", &[], 1000),
        "call ABI word limit exceeded",
    );
    trapped(
        execute(&fixture(vec![arr(17)]), "run", &[], 1000),
        "unsupported call parameter ABI",
    );
    trapped(
        execute(
            &fixture(vec![Ty::Array(Box::new(arr(1)), 1)]),
            "run",
            &[],
            1000,
        ),
        "unsupported owned array element type",
    );
}

#[test]
fn narrow_machine_arithmetic_matches_rust_at_representation_boundaries() {
    macro_rules! compare_width {
        ($prim:ty,$variant:ident,$edges:expr) => {{
            let ty = Ty::$variant;
            let wrap = Value::$variant;
            let edges: &[$prim] = $edges;
            for operator in [BinOp::Add, BinOp::Sub, BinOp::Mul, BinOp::Div, BinOp::Rem] {
                let mut f = fun(op(
                    ty.clone(),
                    operator,
                    e(ty.clone(), E::Local(0)),
                    e(ty.clone(), E::Local(1)),
                ));
                f.locals = vec![local("a", ty.clone()), local("b", ty.clone())];
                f.params = vec![0, 1];
                let p = Program { functions: vec![f] };
                for &a in edges {
                    for &b in edges {
                        let expected = match operator {
                            BinOp::Add => a.checked_add(b),
                            BinOp::Sub => a.checked_sub(b),
                            BinOp::Mul => a.checked_mul(b),
                            BinOp::Div => a.checked_div(b),
                            BinOp::Rem => a.checked_rem(b),
                            _ => unreachable!(),
                        };
                        let actual = execute(&p, "run", &[wrap(a), wrap(b)], 100);
                        match expected {
                            Some(v) => assert_eq!(actual, Outcome::Returned(wrap(v))),
                            None => assert!(
                                matches!(actual, Outcome::Trapped(_)),
                                "{} {a} {operator:?} {b}: {actual:?}",
                                stringify!($variant)
                            ),
                        }
                    }
                }
            }
        }};
    }
    compare_width!(
        i8,
        I8,
        &[i8::MIN, i8::MIN + 1, -2, -1, 0, 1, 2, i8::MAX - 1, i8::MAX]
    );
    compare_width!(
        i16,
        I16,
        &[
            i16::MIN,
            i16::MIN + 1,
            -2,
            -1,
            0,
            1,
            2,
            i16::MAX - 1,
            i16::MAX
        ]
    );
    compare_width!(
        i32,
        I32,
        &[
            i32::MIN,
            i32::MIN + 1,
            -2,
            -1,
            0,
            1,
            2,
            i32::MAX - 1,
            i32::MAX
        ]
    );
    compare_width!(u8, U8, &[0, 1, 2, u8::MAX / 2, u8::MAX - 1, u8::MAX]);
    compare_width!(u16, U16, &[0, 1, 2, u16::MAX / 2, u16::MAX - 1, u16::MAX]);
    compare_width!(u32, U32, &[0, 1, 2, u32::MAX / 2, u32::MAX - 1, u32::MAX]);
}

#[test]
fn exact_width_parameters_literals_and_spec_intermediate_values() {
    for ty in [Ty::I8, Ty::I16, Ty::I32, Ty::U8, Ty::U16, Ty::U32] {
        let (_, max) = ty.integer_bounds().unwrap();
        let value = |n| e(ty.clone(), E::Int(n));
        let sum = op(ty.clone(), BinOp::Add, value(max), value(1));
        let mut f = fun(b(true));
        f.requires = vec![op(Ty::Bool, BinOp::Gt, sum.clone(), value(max))];
        f.ensures = vec![e(
            Ty::Bool,
            E::Unary(
                rable_mir::UnOp::Not,
                Box::new(e(
                    Ty::Bool,
                    E::Fits {
                        ty: ty.clone(),
                        value: Box::new(sum.clone()),
                    },
                )),
            ),
        )];
        assert_eq!(run(f, &[], 100), Outcome::Returned(Value::Bool(true)));
        trapped(run(fun(sum), &[], 100), "machine integer overflow");
        trapped(
            run(fun(value(max + 1)), &[], 100),
            "integer literal outside representation",
        );
    }
    let mut f = fun(e(Ty::U16, E::Local(0)));
    f.locals = vec![local("x", Ty::U16)];
    f.params = vec![0];
    trapped(run(f, &[Value::U8(7)], 100), "argument type mismatch");
    let wrong = op(
        Ty::U16,
        BinOp::Add,
        e(Ty::U8, E::Int(1)),
        e(Ty::U8, E::Int(2)),
    );
    trapped(run(fun(wrong), &[], 100), "integer result type mismatch");
    let wrong = e(
        Ty::I8,
        E::Index(
            Box::new(e(
                Ty::Array(Box::new(Ty::I8), 1),
                E::Array(vec![e(Ty::I8, E::Int(-1))]),
            )),
            Box::new(e(Ty::I8, E::Int(0))),
        ),
    );
    trapped(run(fun(wrong), &[], 100), "index expression type mismatch");
}
#[test]
fn arrays_and_calls_preserve_narrow_signed_values_and_element_types() {
    let a = Ty::Array(Box::new(Ty::I8), 2);
    let at = |kind| {
        e(
            Ty::I8,
            E::Index(Box::new(e(a.clone(), kind)), Box::new(int(1))),
        )
    };
    let mut f = fun(at(E::Local(0)));
    f.name = "narrow".into();
    f.total = true;
    f.locals = vec![Local {
        name: "a".into(),
        ty: a.clone(),
        mutable: false,
    }];
    f.params = vec![0];
    f.ensures = vec![op(Ty::Bool, BinOp::Eq, e(Ty::I8, E::Result), at(E::Old(0)))];
    let mut main = fun(e(Ty::I8, E::Local(0)));
    main.locals = vec![local("result", Ty::I8)];
    main.blocks[0].statements = vec![Statement::Call {
        dest: 0,
        function: "narrow".into(),
        args: vec![e(
            a.clone(),
            E::Array(vec![e(Ty::I8, E::Int(127)), e(Ty::I8, E::Int(-128))]),
        )],
    }];
    let mut program = Program {
        functions: vec![f, main],
    };
    assert_eq!(
        execute(&program, "run", &[], 100),
        Outcome::Returned(Value::I8(-128))
    );
    if let Statement::Call { args, .. } = &mut program.functions[1].blocks[0].statements[0] {
        args[0].kind = E::Array(vec![e(Ty::I8, E::Int(127)), e(Ty::I16, E::Int(-128))]);
    }
    trapped(
        execute(&program, "run", &[], 100),
        "expression type mismatch",
    );
}

#[test]
fn all_integer_cast_width_transitions_preserve_exact_math_value() {
    fn typed(ty: &Ty, n: i128) -> Value {
        match ty {
            Ty::I8 => Value::I8(i8::try_from(n).unwrap()),
            Ty::I16 => Value::I16(i16::try_from(n).unwrap()),
            Ty::I32 => Value::I32(i32::try_from(n).unwrap()),
            Ty::I64 => Value::I64(i64::try_from(n).unwrap()),
            Ty::U8 => Value::U8(u8::try_from(n).unwrap()),
            Ty::U16 => Value::U16(u16::try_from(n).unwrap()),
            Ty::U32 => Value::U32(u32::try_from(n).unwrap()),
            Ty::U64 => Value::U64(u64::try_from(n).unwrap()),
            _ => panic!("invalid integer type"),
        }
    }
    let widths = [
        Ty::I8,
        Ty::I16,
        Ty::I32,
        Ty::I64,
        Ty::U8,
        Ty::U16,
        Ty::U32,
        Ty::U64,
    ];
    for src in &widths {
        for dst in &widths {
            let (smin, smax) = src.integer_bounds().unwrap();
            let (dmin, dmax) = dst.integer_bounds().unwrap();
            let mut f = fun(e(
                dst.clone(),
                E::Cast(Box::new(e(src.clone(), E::Local(0)))),
            ));
            f.locals = vec![local("x", src.clone())];
            f.params = vec![0];
            let p = Program { functions: vec![f] };
            let values = [
                smin,
                smin + 1,
                smax - 1,
                smax,
                0,
                1,
                -1,
                dmin - 1,
                dmin,
                dmin + 1,
                dmax - 1,
                dmax,
                dmax + 1,
            ]
            .into_iter()
            .filter(|n| (smin..=smax).contains(n))
            .collect::<std::collections::BTreeSet<_>>();
            for n in values {
                let actual = execute(&p, "run", &[typed(src, n)], 100);
                if (dmin..=dmax).contains(&n) {
                    assert_eq!(
                        actual,
                        Outcome::Returned(typed(dst, n)),
                        "{src:?}->{dst:?} for {n}"
                    );
                } else {
                    trapped(actual, "cast target out of range");
                }
            }
        }
    }
}
#[test]
fn cast_in_spec_checks_target_but_not_mathematical_intermediate_source_range() {
    let source = op(
        Ty::I8,
        BinOp::Add,
        e(Ty::I8, E::Int(127)),
        e(Ty::I8, E::Int(1)),
    );
    let cast = e(Ty::U8, E::Cast(Box::new(source.clone())));
    let mut f = fun(e(Ty::U8, E::Int(128)));
    f.ensures
        .push(op(Ty::Bool, BinOp::Eq, e(Ty::U8, E::Result), cast.clone()));
    assert_eq!(run(f, &[], 100), Outcome::Returned(Value::U8(128)));
    trapped(run(fun(cast), &[], 100), "machine integer overflow");
    let bad = e(Ty::I8, E::Cast(Box::new(source)));
    let mut f = fun(int(0));
    f.requires
        .push(op(Ty::Bool, BinOp::Eq, bad, e(Ty::I8, E::Int(127))));
    trapped(run(f, &[], 100), "cast target out of range");
    let valid = fun(e(Ty::I64, E::Cast(Box::new(e(Ty::I8, E::Int(-128))))));
    assert_eq!(run(valid, &[], 100), Outcome::Returned(Value::I64(-128)));
}
#[test]
fn fits_is_math_only_and_accepts_cross_width_integer_ranges() {
    let check = |target, value| {
        e(
            Ty::Bool,
            E::Fits {
                ty: target,
                value: Box::new(value),
            },
        )
    };
    let f = check(Ty::U8, e(Ty::I64, E::Int(255)));
    let out = check(Ty::I8, e(Ty::U16, E::Int(128)));
    let mut helper = fun(int(0));
    helper.requires.push(f.clone());
    helper
        .ensures
        .push(e(Ty::Bool, E::Unary(rable_mir::UnOp::Not, Box::new(out))));
    assert_eq!(run(helper, &[], 100), Outcome::Returned(Value::I64(0)));
    trapped(run(fun(f), &[], 100), "invalid Fits expression");
    let mut f = fun(int(0));
    f.requires.push(check(Ty::I64, b(true)));
    trapped(run(f, &[], 100), "invalid Fits expression");
    for bad in [
        e(Ty::U8, E::Cast(Box::new(b(false)))),
        e(Ty::Bool, E::Cast(Box::new(int(1)))),
    ] {
        trapped(run(fun(bad), &[], 100), "integer cast type mismatch");
    }
}
#[test]
fn cast_integrates_with_array_index_and_checked_call_return() {
    let a = Ty::Array(Box::new(Ty::I8), 2);
    let at = e(
        Ty::I8,
        E::Index(
            Box::new(e(a.clone(), E::Local(0))),
            Box::new(e(Ty::U64, E::Cast(Box::new(e(Ty::U8, E::Int(1)))))),
        ),
    );
    let mut f = fun(e(Ty::I16, E::Cast(Box::new(at))));
    f.name = "lookup".into();
    f.total = true;
    f.locals = vec![Local {
        name: "a".into(),
        ty: a.clone(),
        mutable: false,
    }];
    f.params = vec![0];
    let mut caller = fun(e(Ty::I64, E::Cast(Box::new(e(Ty::I16, E::Local(0))))));
    caller.locals = vec![local("r", Ty::I16)];
    caller.blocks[0].statements = vec![Statement::Call {
        dest: 0,
        function: "lookup".into(),
        args: vec![e(
            a,
            E::Array(vec![e(Ty::I8, E::Int(127)), e(Ty::I8, E::Int(-128))]),
        )],
    }];
    assert_eq!(
        execute(
            &Program {
                functions: vec![f, caller]
            },
            "run",
            &[],
            100
        ),
        Outcome::Returned(Value::I64(-128))
    );
}

fn reading_ty(name: &str) -> Ty {
    Ty::Record {
        name: name.into(),
        fields: vec![
            ("offset".into(), Ty::I8),
            ("count".into(), Ty::U32),
            ("valid".into(), Ty::Bool),
        ],
    }
}
fn reading_value(name: &str, count: u32, valid: bool) -> Value {
    Value::Record {
        name: name.into(),
        fields: vec![Value::I8(-4), Value::U32(count), Value::Bool(valid)],
    }
}
fn reading_field(ty: &Ty, base: E, i: usize) -> Expr {
    let Ty::Record { fields, .. } = ty else {
        unreachable!()
    };
    e(
        fields[i].1.clone(),
        E::Field(Box::new(e(ty.clone(), base)), i),
    )
}
fn record_copy_fixture() -> Program {
    let ty = reading_ty("Reading");
    let mut helper = fun(reading_field(&ty, E::Local(2), 1));
    helper.name = "update_copy".into();
    helper.total = true;
    helper.locals = vec![
        Local {
            name: "reading".into(),
            ty: ty.clone(),
            mutable: false,
        },
        Local {
            name: "replacement".into(),
            ty: Ty::U32,
            mutable: false,
        },
        local("copy", ty.clone()),
    ];
    helper.params = vec![0, 1];
    helper.requires = vec![reading_field(&ty, E::Local(0), 2)];
    helper.ensures = vec![
        op(
            Ty::Bool,
            BinOp::Eq,
            e(Ty::U32, E::Result),
            e(Ty::U32, E::Old(1)),
        ),
        op(
            Ty::Bool,
            BinOp::Eq,
            reading_field(&ty, E::Local(0), 1),
            reading_field(&ty, E::Old(0), 1),
        ),
        op(
            Ty::Bool,
            BinOp::Eq,
            reading_field(&ty, E::Local(0), 0),
            reading_field(&ty, E::Old(0), 0),
        ),
    ];
    helper.blocks[0].statements = vec![
        Statement::Assign {
            place: Place::Local(2),
            value: e(ty.clone(), E::Local(0)),
        },
        Statement::Assign {
            place: Place::Local(2),
            value: e(
                ty.clone(),
                E::Record(vec![
                    reading_field(&ty, E::Local(2), 0),
                    e(Ty::U32, E::Local(1)),
                    b(false),
                ]),
            ),
        },
    ];
    let mut caller = fun(op(
        Ty::U32,
        BinOp::Add,
        e(Ty::U32, E::Local(1)),
        reading_field(&ty, E::Local(0), 1),
    ));
    caller.locals = vec![local("r", ty.clone()), local("out", Ty::U32)];
    caller.params = vec![0];
    caller.blocks[0].statements = vec![Statement::Call {
        dest: 1,
        function: "update_copy".into(),
        args: vec![e(ty, E::Local(0)), e(Ty::U32, E::Int(25))],
    }];
    Program {
        functions: vec![helper, caller],
    }
}
#[test]
fn record_calls_copy_heterogeneous_values_and_preserve_old_snapshots() {
    let p = record_copy_fixture();
    assert_eq!(
        execute(&p, "run", &[reading_value("Reading", 17, true)], 1000),
        Outcome::Returned(Value::U32(42))
    );
    trapped(
        execute(&p, "run", &[reading_value("Reading", 17, false)], 1000),
        "call update_copy at block 0 statement 0: precondition false",
    );
    trapped(
        execute(&p, "run", &[reading_value("Unrelated", 17, true)], 1000),
        "record argument type mismatch",
    );
    let wrong = Value::Record {
        name: "Reading".into(),
        fields: vec![Value::I16(-4), Value::U32(17), Value::Bool(true)],
    };
    trapped(execute(&p, "run", &[wrong], 1000), "argument type mismatch");
    let wrong = Value::Record {
        name: "Reading".into(),
        fields: vec![Value::I8(-4), Value::U32(17)],
    };
    trapped(
        execute(&p, "run", &[wrong], 1000),
        "record argument type mismatch",
    );
}
#[test]
fn malformed_record_projection_and_annotation_cannot_type_confuse() {
    let ty = reading_ty("Reading");
    let base = e(
        ty.clone(),
        E::Record(vec![e(Ty::I8, E::Int(-4)), e(Ty::U32, E::Int(17)), b(true)]),
    );
    let good = e(Ty::I8, E::Field(Box::new(base.clone()), 0));
    assert_eq!(run(fun(good), &[], 100), Outcome::Returned(Value::I8(-4)));
    for bad in [
        e(Ty::I16, E::Field(Box::new(base.clone()), 0)),
        e(
            Ty::I8,
            E::Field(
                Box::new(e(
                    ty.clone(),
                    E::Record(vec![
                        e(Ty::I16, E::Int(-4)),
                        e(Ty::U32, E::Int(17)),
                        b(true),
                    ]),
                )),
                0,
            ),
        ),
    ] {
        trapped(run(fun(bad), &[], 100), "record field type mismatch");
    }
    trapped(
        run(
            fun(e(Ty::I8, E::Field(Box::new(base.clone()), 3))),
            &[],
            100,
        ),
        "record field index out of range",
    );
    trapped(
        run(
            fun(e(
                Ty::Bool,
                E::Binary(BinOp::Eq, Box::new(base.clone()), Box::new(base)),
            )),
            &[],
            100,
        ),
        "equality type mismatch",
    );
    let mut bad = record_copy_fixture();
    bad.functions[1].locals[0].ty = reading_ty("Unrelated");
    // Update every caller-side use consistently; the call's declared
    // argument type must still disagree with the actual callee signature.
    if let Statement::Call { args, .. } = &mut bad.functions[1].blocks[0].statements[0] {
        args[0].ty = reading_ty("Unrelated");
    }
    bad.functions[1].blocks[0].terminator = Terminator::Return(op(
        Ty::U32,
        BinOp::Add,
        e(Ty::U32, E::Local(1)),
        reading_field(&reading_ty("Unrelated"), E::Local(0), 1),
    ));
    trapped(
        execute(&bad, "run", &[reading_value("Unrelated", 17, true)], 1000),
        "call argument type mismatch",
    );
}

#[test]
fn malformed_record_layouts_and_record_result_abi_fail_closed() {
    let good = reading_ty("Reading");
    let bad_types = [
        Ty::Record {
            name: "Empty".into(),
            fields: vec![],
        },
        Ty::Record {
            name: "Dup".into(),
            fields: vec![("same".into(), Ty::I8), ("same".into(), Ty::U8)],
        },
        // A recursive nominal-by-value identity is invalid even if
        // hand-built as a finite, contradictory nested type tree.
        Ty::Record {
            name: "Reading".into(),
            fields: vec![("recursive".into(), good.clone())],
        },
        Ty::Record {
            name: "NestedArrayField".into(),
            fields: vec![(
                "array".into(),
                Ty::Array(Box::new(Ty::Array(Box::new(Ty::I8), 1)), 1),
            )],
        },
        Ty::Record {
            name: "Long".into(),
            fields: (0..17).map(|i| (format!("field{i}"), Ty::U8)).collect(),
        },
    ];
    for ty in bad_types {
        let mut f = fun(int(0));
        f.locals = vec![local("invalid", ty)];
        trapped(run(f, &[], 100), "invalid record layout");
    }
    let mut f = fun(int(0));
    f.locals = vec![local("bad", Ty::Array(Box::new(good.clone()), 32))];
    trapped(run(f, &[], 100), "invalid owned record array layout");
    let mut f = fun(int(0));
    f.locals = vec![
        local("first", good.clone()),
        local(
            "second",
            Ty::Record {
                name: "Reading".into(),
                fields: vec![("offset".into(), Ty::U8)],
            },
        ),
    ];
    trapped(run(f, &[], 100), "inconsistent nominal record layout");
    let record = e(
        good,
        E::Record(vec![e(Ty::I8, E::Int(-4)), e(Ty::U32, E::Int(17)), b(true)]),
    );
    let mut main = fun(record);
    main.name = "main".into();
    main.total = true;
    trapped(
        execute(
            &Program {
                functions: vec![main],
            },
            "main",
            &[],
            100,
        ),
        "aggregate main return unsupported",
    );
}
#[test]
fn mixed_record_abi_word_limit_matches_source_field_count() {
    let ty = Ty::Record {
        name: "Large".into(),
        fields: (0..16).map(|i| (format!("f{i}"), Ty::U8)).collect(),
    };
    let fixture = |extra: bool| {
        let mut helper = fun(int(42));
        helper.total = true;
        helper.name = "large".into();
        helper.locals = vec![
            Local {
                name: "a".into(),
                ty: ty.clone(),
                mutable: false,
            },
            Local {
                name: "b".into(),
                ty: ty.clone(),
                mutable: false,
            },
        ];
        helper.params = vec![0, 1];
        let constructor = || {
            e(
                ty.clone(),
                E::Record((0..16).map(|i| e(Ty::U8, E::Int(i))).collect()),
            )
        };
        let mut args = vec![constructor(), constructor()];
        if extra {
            helper.locals.push(Local {
                name: "overflow".into(),
                ty: Ty::Bool,
                mutable: false,
            });
            helper.params.push(2);
            args.push(b(true));
        }
        let mut caller = fun(loc(0));
        caller.locals.push(local("result", Ty::I64));
        caller.blocks[0].statements = vec![Statement::Call {
            dest: 0,
            function: "large".into(),
            args,
        }];
        Program {
            functions: vec![helper, caller],
        }
    };
    assert_eq!(
        execute(&fixture(false), "run", &[], 1000),
        Outcome::Returned(Value::I64(42))
    );
    trapped(
        execute(&fixture(true), "run", &[], 1000),
        "call ABI word limit exceeded",
    );
}

#[test]
fn literal_annotation_cannot_redefine_an_existing_nominal_record() {
    let ty = reading_ty("Reading");
    let fake = Ty::Record {
        name: "Reading".into(),
        fields: vec![("offset".into(), Ty::I16)],
    };
    let expr = e(
        Ty::I16,
        E::Field(
            Box::new(e(fake, E::Record(vec![e(Ty::I16, E::Int(123))]))),
            0,
        ),
    );
    let mut f = fun(expr);
    f.locals.push(local("declared", ty));
    trapped(run(f, &[], 100), "inconsistent nominal record layout");
}

#[test]
fn aggregate_record_returns_copy_independent_values_and_old_snapshots() {
    let ty = reading_ty("Reading");
    let mut helper = fun(e(ty.clone(), E::Local(0)));
    helper.total = true;
    helper.name = "identity".into();
    helper.locals = vec![Local {
        name: "input".into(),
        ty: ty.clone(),
        mutable: false,
    }];
    helper.params = vec![0];
    helper.ensures = vec![
        op(
            Ty::Bool,
            BinOp::Eq,
            reading_field(&ty, E::Result, 0),
            reading_field(&ty, E::Old(0), 0),
        ),
        op(
            Ty::Bool,
            BinOp::Eq,
            reading_field(&ty, E::Result, 1),
            reading_field(&ty, E::Old(0), 1),
        ),
        op(
            Ty::Bool,
            BinOp::Eq,
            reading_field(&ty, E::Result, 2),
            reading_field(&ty, E::Old(0), 2),
        ),
    ];
    let mut caller = fun(op(
        Ty::U32,
        BinOp::Add,
        reading_field(&ty, E::Local(0), 1),
        reading_field(&ty, E::Local(2), 1),
    ));
    caller.locals = vec![
        local("original", ty.clone()),
        local("a", ty.clone()),
        local("b", ty.clone()),
    ];
    caller.params = vec![0];
    let literal = |n| {
        e(
            ty.clone(),
            E::Record(vec![e(Ty::I8, E::Int(-4)), e(Ty::U32, E::Int(n)), b(true)]),
        )
    };
    caller.blocks[0].statements = vec![
        Statement::Call {
            dest: 1,
            function: "identity".into(),
            args: vec![e(ty.clone(), E::Local(0))],
        },
        Statement::Call {
            dest: 2,
            function: "identity".into(),
            args: vec![literal(25)],
        },
        Statement::Assign {
            place: Place::Local(1),
            value: literal(99),
        },
    ];
    let p = Program {
        functions: vec![helper, caller],
    };
    assert_eq!(
        execute(&p, "identity", &[reading_value("Reading", 17, true)], 1000),
        Outcome::Returned(reading_value("Reading", 17, true))
    );
    assert_eq!(
        execute(&p, "run", &[reading_value("Reading", 17, true)], 1000),
        Outcome::Returned(Value::U32(42))
    );
    let mut bad = p.clone();
    bad.functions[0].ensures[1] = b(false);
    trapped(
        execute(&bad, "run", &[reading_value("Reading", 17, true)], 1000),
        "call identity at block 0 statement 0: postcondition false",
    );
}
#[test]
fn returned_arrays_pass_onward_without_aliasing_and_empty_result_is_initialized() {
    let a = Ty::Array(Box::new(Ty::U8), 2);
    let at = |base: E, i: i128| {
        e(
            Ty::U8,
            E::Index(Box::new(e(a.clone(), base)), Box::new(int(i))),
        )
    };
    let mut helper = fun(e(a.clone(), E::Local(1)));
    helper.total = true;
    helper.name = "replace".into();
    helper.locals = vec![
        Local {
            name: "input".into(),
            ty: a.clone(),
            mutable: false,
        },
        local("copy", a.clone()),
    ];
    helper.params = vec![0];
    helper.blocks[0].statements = vec![
        Statement::Assign {
            place: Place::Local(1),
            value: e(a.clone(), E::Local(0)),
        },
        Statement::Assign {
            place: Place::Index {
                local: 1,
                index: int(1),
            },
            value: e(Ty::U8, E::Int(25)),
        },
    ];
    helper.ensures = vec![
        op(Ty::Bool, BinOp::Eq, at(E::Result, 0), at(E::Old(0), 0)),
        op(Ty::Bool, BinOp::Eq, at(E::Result, 1), e(Ty::U8, E::Int(25))),
    ];
    let empty_ty = Ty::Array(Box::new(Ty::U8), 0);
    let mut empty = fun(e(empty_ty.clone(), E::Array(vec![])));
    empty.total = true;
    empty.name = "empty".into();
    empty.ensures = vec![op(
        Ty::Bool,
        BinOp::Eq,
        e(Ty::U64, E::Len(Box::new(e(empty_ty.clone(), E::Result)))),
        uint(0),
    )];
    let mut pick = fun(at(E::Local(0), 1));
    pick.total = true;
    pick.name = "pick".into();
    pick.locals = vec![
        Local {
            name: "arr".into(),
            ty: a.clone(),
            mutable: false,
        },
        Local {
            name: "empty".into(),
            ty: empty_ty.clone(),
            mutable: false,
        },
    ];
    pick.params = vec![0, 1];
    let mut caller = fun(op(
        Ty::U8,
        BinOp::Add,
        e(Ty::U8, E::Local(3)),
        at(E::Local(0), 1),
    ));
    caller.locals = vec![
        local("original", a.clone()),
        local("copy", a.clone()),
        local("empty", empty_ty.clone()),
        local("out", Ty::U8),
    ];
    caller.params = vec![0];
    caller.blocks[0].statements = vec![
        Statement::Call {
            dest: 1,
            function: "replace".into(),
            args: vec![e(a.clone(), E::Local(0))],
        },
        Statement::Call {
            dest: 2,
            function: "empty".into(),
            args: vec![],
        },
        Statement::Call {
            dest: 3,
            function: "pick".into(),
            args: vec![e(a, E::Local(1)), e(empty_ty, E::Local(2))],
        },
    ];
    let p = Program {
        functions: vec![helper, empty, pick, caller],
    };
    let data = Value::Array(vec![Value::U8(7), Value::U8(17)]);
    assert_eq!(
        execute(&p, "replace", std::slice::from_ref(&data), 1000),
        Outcome::Returned(Value::Array(vec![Value::U8(7), Value::U8(25)]))
    );
    assert_eq!(
        execute(&p, "empty", &[], 1000),
        Outcome::Returned(Value::Array(vec![]))
    );
    assert_eq!(
        execute(&p, "run", &[data], 1000),
        Outcome::Returned(Value::U8(42))
    );
}
#[test]
fn hidden_result_pointer_counts_towards_signature_word_limit_even_for_empty_result() {
    let arr = |n| Ty::Array(Box::new(Ty::U8), n);
    let fixture = |words: usize, returned_len: usize| {
        let mut f = fun(e(
            arr(returned_len),
            E::Array((0..returned_len).map(|_| e(Ty::U8, E::Int(0))).collect()),
        ));
        f.total = true;
        f.name = "empty_or_array".into();
        f.locals = vec![
            Local {
                name: "first".into(),
                ty: arr(16),
                mutable: false,
            },
            Local {
                name: "second".into(),
                ty: arr(words - 16),
                mutable: false,
            },
        ];
        f.params = vec![0, 1];
        f
    };
    let args = |words: usize| {
        vec![
            Value::Array(vec![Value::U8(0); 16]),
            Value::Array(vec![Value::U8(0); words - 16]),
        ]
    };
    for result_len in [0, 16] {
        let f = fixture(31, result_len);
        assert_eq!(
            execute(
                &Program { functions: vec![f] },
                "empty_or_array",
                &args(31),
                1000
            ),
            Outcome::Returned(Value::Array(vec![Value::U8(0); result_len]))
        );
        let f = fixture(32, result_len);
        trapped(
            execute(
                &Program { functions: vec![f] },
                "empty_or_array",
                &args(32),
                1000,
            ),
            "call ABI word limit exceeded",
        );
    }
}
#[test]
fn aggregate_return_rejects_bad_shape_non_total_and_main_abi() {
    let arr = Ty::Array(Box::new(Ty::U8), 1);
    let mut f = fun(e(arr.clone(), E::Array(vec![e(Ty::U8, E::Int(1))])));
    trapped(
        run(f.clone(), &[], 100),
        "aggregate-return helper must be total",
    );
    f.total = true;
    f.blocks[0].terminator = Terminator::Return(e(arr.clone(), E::Array(vec![])));
    trapped(run(f, &[], 100), "expression type mismatch");
    let mut f = fun(e(Ty::Array(Box::new(Ty::U8), 17), E::Array(vec![])));
    f.total = true;
    trapped(run(f, &[], 100), "unsupported aggregate return type");
    let mut f = fun(e(Ty::Array(Box::new(arr.clone()), 2), E::Array(vec![])));
    f.total = true;
    trapped(run(f, &[], 100), "unsupported aggregate return type");
    let mut f = fun(e(arr, E::Array(vec![e(Ty::U8, E::Int(1))])));
    f.name = "main".into();
    f.total = true;
    trapped(
        execute(&Program { functions: vec![f] }, "main", &[], 100),
        "aggregate main return unsupported",
    );
}

fn state_ty(name: &str) -> Ty {
    Ty::Enum {
        name: name.into(),
        variants: vec!["Idle".into(), "Ready".into(), "Done".into()],
    }
}
fn state_value(name: &str, variant: &str) -> Value {
    Value::Enum {
        name: name.into(),
        variant: variant.into(),
    }
}
fn state_variant(ty: &Ty, tag: usize) -> Expr {
    e(ty.clone(), E::EnumVariant(tag))
}
fn enum_fixture() -> Program {
    let ty = state_ty("State");
    let mut next = fun(state_variant(&ty, 1));
    next.name = "next".into();
    next.total = true;
    next.locals = vec![Local {
        name: "state".into(),
        ty: ty.clone(),
        mutable: false,
    }];
    next.params = vec![0];
    let input = e(ty.clone(), E::Local(0));
    next.blocks = vec![
        block(Terminator::Branch {
            condition: op(Ty::Bool, BinOp::Eq, input.clone(), state_variant(&ty, 0)),
            then_block: 1,
            else_block: 2,
        }),
        block(Terminator::Return(state_variant(&ty, 1))),
        block(Terminator::Return(state_variant(&ty, 2))),
    ];
    let old = e(ty.clone(), E::Old(0));
    let result = e(ty.clone(), E::Result);
    next.ensures = vec![
        op(
            Ty::Bool,
            BinOp::Or,
            op(Ty::Bool, BinOp::Ne, old.clone(), state_variant(&ty, 0)),
            op(Ty::Bool, BinOp::Eq, result.clone(), state_variant(&ty, 1)),
        ),
        op(
            Ty::Bool,
            BinOp::Or,
            op(Ty::Bool, BinOp::Eq, old, state_variant(&ty, 0)),
            op(Ty::Bool, BinOp::Eq, result, state_variant(&ty, 2)),
        ),
    ];
    let mut caller = fun(int(42));
    caller.locals = vec![local("state1", ty.clone()), local("state2", ty.clone())];
    caller.blocks[0].statements = vec![
        Statement::Call {
            dest: 0,
            function: "next".into(),
            args: vec![state_variant(&ty, 0)],
        },
        Statement::Call {
            dest: 1,
            function: "next".into(),
            args: vec![e(ty.clone(), E::Local(0))],
        },
    ];
    caller.blocks[0].terminator = Terminator::Branch {
        condition: op(
            Ty::Bool,
            BinOp::Eq,
            e(ty.clone(), E::Local(1)),
            state_variant(&ty, 2),
        ),
        then_block: 1,
        else_block: 2,
    };
    caller.blocks.push(block(Terminator::Return(int(42))));
    caller.blocks.push(block(Terminator::Return(int(0))));
    Program {
        functions: vec![next, caller],
    }
}
#[test]
fn enum_value_cells_and_call_contracts_preserve_nominal_state() {
    let p = enum_fixture();
    for (from, to) in [("Idle", "Ready"), ("Ready", "Done"), ("Done", "Done")] {
        assert_eq!(
            execute(&p, "next", &[state_value("State", from)], 1000),
            Outcome::Returned(state_value("State", to))
        );
    }
    assert_eq!(
        execute(&p, "run", &[], 1000),
        Outcome::Returned(Value::I64(42))
    );
    trapped(
        execute(&p, "next", &[state_value("Other", "Idle")], 1000),
        "enum argument type mismatch",
    );
    trapped(
        execute(&p, "next", &[state_value("State", "Unknown")], 1000),
        "unknown enum variant",
    );
    trapped(
        execute(&p, "next", &[Value::U64(0)], 1000),
        "argument type mismatch",
    );
    let mut bad = p.clone();
    bad.functions[0].ensures[0] = b(false);
    trapped(
        execute(&bad, "run", &[], 1000),
        "call next at block 0 statement 0: postcondition false",
    );
}
#[test]
fn enum_layouts_and_literal_tag_range_are_checked_before_execution() {
    let ty = state_ty("State");
    let mut f = fun(int(0));
    f.blocks.push(block(Terminator::Return(e(
        Ty::Bool,
        E::Binary(
            BinOp::Eq,
            Box::new(state_variant(&ty, 3)),
            Box::new(state_variant(&ty, 1)),
        ),
    ))));
    trapped(run(f, &[], 100), "enum variant out of range");
    let cases = [
        Ty::Enum {
            name: "Empty".into(),
            variants: vec![],
        },
        Ty::Enum {
            name: "Duplicate".into(),
            variants: vec!["Same".into(), "Same".into()],
        },
        Ty::Enum {
            name: "Huge".into(),
            variants: (0..17).map(|i| format!("V{i}")).collect(),
        },
    ];
    for ty in cases {
        let mut f = fun(int(0));
        f.locals.push(local("invalid", ty));
        trapped(run(f, &[], 100), "invalid enum layout");
    }
    let mut f = fun(int(0));
    f.locals = vec![
        local("original", ty.clone()),
        local(
            "conflict",
            Ty::Enum {
                name: "State".into(),
                variants: vec!["Ready".into(), "Idle".into(), "Done".into()],
            },
        ),
    ];
    trapped(run(f, &[], 100), "inconsistent nominal enum layout");
    let mut f = fun(int(0));
    f.locals = vec![
        local("record", reading_ty("State")),
        local("enum", ty.clone()),
    ];
    trapped(run(f, &[], 100), "inconsistent nominal enum layout");
    let mut f = fun(int(0));
    f.locals.push(local("state", state_ty("run")));
    trapped(
        run(f, &[], 100),
        "nominal type conflicts with function name",
    );
}
#[test]
fn non_nominal_integer_and_aggregate_use_of_enums_is_rejected() {
    let state = state_ty("State");
    let other = state_ty("Other");
    trapped(
        run(
            fun(op(
                Ty::Bool,
                BinOp::Eq,
                state_variant(&state, 0),
                state_variant(&other, 0),
            )),
            &[],
            100,
        ),
        "equality type mismatch",
    );
    trapped(
        run(
            fun(e(Ty::I64, E::Cast(Box::new(state_variant(&state, 0))))),
            &[],
            100,
        ),
        "integer cast type mismatch",
    );
    trapped(
        run(fun(e(state.clone(), E::Cast(Box::new(int(0))))), &[], 100),
        "integer cast type mismatch",
    );
    trapped(
        run(
            fun(op(
                state.clone(),
                BinOp::Add,
                state_variant(&state, 1),
                state_variant(&state, 2),
            )),
            &[],
            100,
        ),
        "integer operand type mismatch",
    );
    trapped(
        run(fun(e(state.clone(), E::Int(1))), &[], 100),
        "integer literal outside representation",
    );
    for ty in [
        Ty::Array(Box::new(state.clone()), 1),
        Ty::Ref {
            inner: Box::new(state.clone()),
            mutable: false,
        },
    ] {
        let mut f = fun(int(0));
        f.locals.push(local("nested", ty));
        trapped(run(f, &[], 100), "nested enums unsupported");
    }
    let mut f = fun(int(0));
    f.locals.push(local(
        "record",
        Ty::Record {
            name: "NestedEnum".into(),
            fields: vec![("field".into(), state.clone())],
        },
    ));
    trapped(run(f, &[], 100), "invalid record layout");
    let mut f = fun(state_variant(&state, 2));
    f.name = "main".into();
    trapped(
        execute(&Program { functions: vec![f] }, "main", &[], 100),
        "enum main return unsupported",
    );
    assert!(
        rable_semantics::expected_linux_exit(&Outcome::Returned(state_value("State", "Ready")))
            .is_err()
    );
}

fn reply_ty(name: &str) -> Ty {
    Ty::Sum {
        name: name.into(),
        variants: vec![
            ("Empty".into(), vec![]),
            ("Fail".into(), vec![Ty::U8]),
            ("Ok".into(), vec![Ty::I16, Ty::Bool]),
        ],
    }
}
fn reply_value(name: &str, variant: &str, fields: Vec<Value>) -> Value {
    Value::Sum {
        name: name.into(),
        variant: variant.into(),
        fields,
    }
}
fn sum_value(ty: &Ty, variant: usize, fields: Vec<Expr>) -> Expr {
    e(ty.clone(), E::SumVariant { variant, fields })
}
fn sum_field(ty: &Ty, base: E, variant: usize, field: usize) -> Expr {
    let Ty::Sum { variants, .. } = ty else {
        unreachable!()
    };
    e(
        variants[variant].1[field].clone(),
        E::SumField {
            base: Box::new(e(ty.clone(), base)),
            variant,
            field,
        },
    )
}
fn sum_tag(ty: &Ty, base: E) -> Expr {
    e(Ty::U64, E::SumTag(Box::new(e(ty.clone(), base))))
}
fn typed_sum_identity(ty: &Ty) -> Function {
    let mut f = fun(e(ty.clone(), E::Local(0)));
    f.name = "identity".into();
    f.total = true;
    f.locals = vec![Local {
        name: "input".into(),
        ty: ty.clone(),
        mutable: false,
    }];
    f.params = vec![0];
    f.ensures = vec![op(
        Ty::Bool,
        BinOp::Eq,
        e(ty.clone(), E::Result),
        e(ty.clone(), E::Old(0)),
    )];
    f
}
#[test]
fn active_payloads_copy_by_value_across_calls_and_keep_exact_nominal_shape() {
    let ty = reply_ty("Reply");
    let f = typed_sum_identity(&ty);
    let mut caller = fun(sum_field(&ty, E::Local(0), 2, 0));
    caller.locals = vec![local("first", ty.clone()), local("second", ty.clone())];
    let first = sum_value(&ty, 2, vec![e(Ty::I16, E::Int(-42)), b(true)]);
    let second = sum_value(&ty, 1, vec![e(Ty::U8, E::Int(255))]);
    caller.blocks[0].statements = vec![
        Statement::Call {
            dest: 0,
            function: "identity".into(),
            args: vec![first],
        },
        Statement::Call {
            dest: 1,
            function: "identity".into(),
            args: vec![second],
        },
        Statement::Assign {
            place: Place::Local(1),
            value: sum_value(&ty, 0, vec![]),
        },
    ];
    let p = Program {
        functions: vec![f, caller],
    };
    assert_eq!(
        execute(&p, "run", &[], 1000),
        Outcome::Returned(Value::I16(-42))
    );
    let inputs = [
        reply_value("Reply", "Empty", vec![]),
        reply_value("Reply", "Fail", vec![Value::U8(255)]),
        reply_value("Reply", "Ok", vec![Value::I16(-42), Value::Bool(true)]),
    ];
    for input in inputs {
        assert_eq!(
            execute(&p, "identity", std::slice::from_ref(&input), 1000),
            Outcome::Returned(input)
        );
    }
    let mismatch = reply_value("Other", "Empty", vec![]);
    trapped(
        execute(&p, "identity", &[mismatch], 1000),
        "sum argument type mismatch",
    );
    let unknown = reply_value("Reply", "Unknown", vec![]);
    trapped(
        execute(&p, "identity", &[unknown], 1000),
        "unknown sum variant",
    );
    let wrong = reply_value("Reply", "Fail", vec![Value::U8(255), Value::Bool(true)]);
    trapped(
        execute(&p, "identity", &[wrong], 1000),
        "sum argument payload shape mismatch",
    );
    let wrong = reply_value("Reply", "Fail", vec![Value::I8(3)]);
    trapped(
        execute(&p, "identity", &[wrong], 1000),
        "argument type mismatch",
    );
}
#[test]
fn sum_tag_and_payload_equality_do_not_expose_inactive_cells() {
    let ty = reply_ty("Reply");
    let empty = sum_value(&ty, 0, vec![]);
    let fail = |n| sum_value(&ty, 1, vec![e(Ty::U8, E::Int(n))]);
    let ok = |n, bv| sum_value(&ty, 2, vec![e(Ty::I16, E::Int(n)), b(bv)]);
    for (a, b, eq) in [
        (empty.clone(), empty.clone(), true),
        (empty.clone(), fail(0), false),
        (fail(3), fail(3), true),
        (fail(3), fail(4), false),
        (ok(-3, true), ok(-3, false), false),
        (ok(-3, true), ok(-3, true), true),
    ] {
        assert_eq!(
            run(fun(op(Ty::Bool, BinOp::Eq, a.clone(), b.clone())), &[], 100),
            Outcome::Returned(Value::Bool(eq))
        );
        assert_eq!(
            run(fun(op(Ty::Bool, BinOp::Ne, a, b)), &[], 100),
            Outcome::Returned(Value::Bool(!eq))
        );
    }
    assert_eq!(
        run(fun(e(Ty::U64, E::SumTag(Box::new(ok(-3, true))))), &[], 100),
        Outcome::Returned(Value::U64(2))
    );
}
#[test]
fn payload_partiality_applies_in_runtime_and_contracts_with_lazy_guards() {
    let ty = reply_ty("Reply");
    let empty = E::SumVariant {
        variant: 0,
        fields: vec![],
    };
    let projection = sum_field(&ty, empty.clone(), 1, 0);
    trapped(
        run(fun(projection.clone()), &[], 100),
        "sum payload variant mismatch",
    );
    let compare = op(Ty::Bool, BinOp::Eq, projection, e(Ty::U8, E::Int(0)));
    let mut f = fun(int(0));
    f.ensures = vec![compare.clone()];
    trapped(run(f, &[], 100), "sum payload variant mismatch");
    let guard = op(Ty::Bool, BinOp::Ne, sum_tag(&ty, empty), uint(1));
    let mut f = fun(int(0));
    f.ensures = vec![op(Ty::Bool, BinOp::Or, guard, compare)];
    assert_eq!(run(f, &[], 100), Outcome::Returned(Value::I64(0)));
    let mut f = typed_sum_identity(&ty);
    // Guarded postcondition may access only the relevant active payload.
    let guard = op(Ty::Bool, BinOp::Ne, sum_tag(&ty, E::Result), uint(2));
    let compare = op(
        Ty::Bool,
        BinOp::Eq,
        sum_field(&ty, E::Result, 2, 0),
        sum_field(&ty, E::Old(0), 2, 0),
    );
    f.ensures.push(op(Ty::Bool, BinOp::Or, guard, compare));
    let p = Program { functions: vec![f] };
    let v = reply_value("Reply", "Empty", vec![]);
    assert_eq!(
        execute(&p, "identity", std::slice::from_ref(&v), 100),
        Outcome::Returned(v)
    );
}
#[test]
fn malformed_sum_shape_and_annotations_are_rejected_including_unreachable() {
    let ty = reply_ty("Reply");
    // A direct nested sum is now a valid type annotation, even when unused.
    let nested = Ty::Sum {
        name: "Nested".into(),
        variants: vec![("A".into(), vec![ty.clone()])],
    };
    let mut valid = fun(int(0));
    valid.locals.push(local("nested", nested));
    assert_eq!(run(valid, &[], 100), Outcome::Returned(Value::I64(0)));
    let malformed = [
        Ty::Sum {
            name: "NoPayload".into(),
            variants: vec![("A".into(), vec![])],
        },
        Ty::Sum {
            name: "Duplicate".into(),
            variants: vec![("A".into(), vec![Ty::I8]), ("A".into(), vec![])],
        },
        Ty::Sum {
            name: "TooWide".into(),
            variants: vec![
                ("A".into(), vec![Ty::I8; 8]),
                ("B".into(), vec![Ty::I16; 8]),
            ],
        },
        Ty::Sum {
            name: "NestedArray".into(),
            variants: vec![("A".into(), vec![Ty::Array(Box::new(ty.clone()), 0)])],
        },
        Ty::Sum {
            // Same nominal identity as a contained declaration, with a
            // different shape: not a valid finite direct nested sum.
            name: "Reply".into(),
            variants: vec![("A".into(), vec![ty.clone()])],
        },
        Ty::Sum {
            name: "TooMany".into(),
            variants: (0..17).map(|i| (format!("V{i}"), vec![Ty::U8])).collect(),
        },
    ];
    for ty in malformed {
        let mut f = fun(int(0));
        f.locals.push(local("bad", ty));
        trapped(run(f, &[], 100), "invalid sum layout");
    }
    for (bad, label) in [
        (sum_value(&ty, 3, vec![]), "sum variant out of range"),
        (
            sum_value(&ty, 1, vec![]),
            "sum constructor payload type mismatch",
        ),
        (
            sum_value(&ty, 1, vec![int(3)]),
            "sum constructor payload type mismatch",
        ),
        (
            e(
                Ty::U8,
                E::SumField {
                    base: Box::new(sum_value(&ty, 0, vec![])),
                    variant: 0,
                    field: 0,
                },
            ),
            "sum payload field index out of range",
        ),
        (
            e(
                Ty::I16,
                E::SumField {
                    base: Box::new(sum_value(&ty, 0, vec![])),
                    variant: 1,
                    field: 0,
                },
            ),
            "sum payload field type mismatch",
        ),
        (
            e(Ty::I64, E::SumTag(Box::new(sum_value(&ty, 0, vec![])))),
            "invalid sum tag projection",
        ),
    ] {
        let mut f = fun(int(0));
        f.blocks.push(block(Terminator::Return(bad)));
        trapped(run(f, &[], 100), label);
    }
    let conflict = Ty::Sum {
        name: "Reply".into(),
        variants: vec![("Alt".into(), vec![Ty::I8])],
    };
    let mut f = fun(int(0));
    f.locals = vec![local("one", ty.clone()), local("other", conflict)];
    trapped(run(f, &[], 100), "inconsistent nominal sum layout");
    let mut f = fun(int(0));
    f.locals = vec![local("nested", Ty::Array(Box::new(ty.clone()), 1))];
    trapped(run(f, &[], 100), "nested enums unsupported");
    let mut f = fun(sum_value(&ty, 0, vec![]));
    f.total = true;
    f.name = "main".into();
    trapped(
        execute(&Program { functions: vec![f] }, "main", &[], 100),
        "aggregate main return unsupported",
    );
    trapped(
        run(
            fun(e(Ty::U64, E::Cast(Box::new(sum_value(&ty, 0, vec![]))))),
            &[],
            100,
        ),
        "integer cast type mismatch",
    );
    let other = reply_ty("Other");
    trapped(
        run(
            fun(op(
                Ty::Bool,
                BinOp::Eq,
                sum_value(&ty, 0, vec![]),
                sum_value(&other, 0, vec![]),
            )),
            &[],
            100,
        ),
        "equality type mismatch",
    );
}
#[test]
fn sum_abi_counts_all_inactive_slots_and_hidden_result_word() {
    let ty = Ty::Sum {
        name: "Wide".into(),
        variants: vec![("Empty".into(), vec![]), ("Big".into(), vec![Ty::U8; 15])],
    };
    let fixture = |words: usize| {
        let mut f = typed_sum_identity(&ty);
        f.params.push(1);
        f.locals.push(Local {
            name: "padding".into(),
            ty: Ty::Array(Box::new(Ty::U8), words),
            mutable: false,
        });
        f
    };
    let v = reply_value("Wide", "Empty", vec![]);
    for (words, valid) in [(15, true), (16, false)] {
        let args = vec![v.clone(), Value::Array(vec![Value::U8(0); words])];
        let f = fixture(words);
        let p = Program { functions: vec![f] };
        if valid {
            assert_eq!(
                execute(&p, "identity", &args, 1000),
                Outcome::Returned(v.clone())
            );
        } else {
            trapped(
                execute(&p, "identity", &args, 1000),
                "call ABI word limit exceeded",
            );
        }
    }
}

// Concrete instances are ordinary exact nominal records after MIR
// monomorphization. These independently authored direct MIR tests pin the
// runtime identity/copy rules without relying on the source preprocessor.
fn instance_record(name: &str, fields: Vec<(&str, Ty)>) -> Ty {
    Ty::Record {
        name: name.into(),
        fields: fields.into_iter().map(|(n, t)| (n.into(), t)).collect(),
    }
}
fn instance_field(ty: &Ty, base: E, i: usize) -> Expr {
    let Ty::Record { fields, .. } = ty else {
        unreachable!()
    };
    e(
        fields[i].1.clone(),
        E::Field(Box::new(e(ty.clone(), base)), i),
    )
}
fn instance_value(name: &str, fields: Vec<Value>) -> Value {
    Value::Record {
        name: name.into(),
        fields,
    }
}
fn instance_identity(name: &str, ty: &Ty) -> Function {
    let Ty::Record { fields, .. } = ty else {
        unreachable!()
    };
    let mut f = fun(e(ty.clone(), E::Local(0)));
    f.name = name.into();
    f.total = true;
    f.locals = vec![Local {
        name: "input".into(),
        ty: ty.clone(),
        mutable: false,
    }];
    f.params = vec![0];
    f.ensures = (0..fields.len())
        .map(|i| {
            op(
                Ty::Bool,
                BinOp::Eq,
                instance_field(ty, E::Result, i),
                instance_field(ty, E::Old(0), i),
            )
        })
        .collect();
    f
}
#[test]
fn concrete_generic_record_instances_preserve_mangled_identity_and_exact_field_types() {
    let i = "__rable_mono_3_Box_i8";
    let u = "__rable_mono_3_Box_u8";
    let signed = instance_record(i, vec![("value", Ty::I8)]);
    let unsigned = instance_record(u, vec![("value", Ty::U8)]);
    let pi = instance_identity("id_i8", &signed);
    let pu = instance_identity("id_u8", &unsigned);
    let p = Program {
        functions: vec![pi, pu],
    };
    let vi = instance_value(i, vec![Value::I8(-128)]);
    let vu = instance_value(u, vec![Value::U8(255)]);
    assert_eq!(
        execute(&p, "id_i8", std::slice::from_ref(&vi), 100),
        Outcome::Returned(vi.clone())
    );
    assert_eq!(
        execute(&p, "id_u8", std::slice::from_ref(&vu), 100),
        Outcome::Returned(vu.clone())
    );
    trapped(
        execute(&p, "id_i8", &[vu], 100),
        "record argument type mismatch",
    );
    trapped(
        execute(&p, "id_u8", &[vi], 100),
        "record argument type mismatch",
    );
    trapped(
        execute(
            &p,
            "id_i8",
            &[instance_value("Box", vec![Value::I8(-128)])],
            100,
        ),
        "record argument type mismatch",
    );
    trapped(
        execute(&p, "id_i8", &[instance_value(i, vec![Value::U8(128)])], 100),
        "argument type mismatch",
    );
}

#[test]
fn same_template_phantom_parameters_remain_nominally_distinct_even_with_identical_layout() {
    let i = "__rable_mono_7_Phantom_i8";
    let u = "__rable_mono_7_Phantom_u8";
    let signed = instance_record(i, vec![("flag", Ty::Bool)]);
    let unsigned = instance_record(u, vec![("flag", Ty::Bool)]);
    let p = Program {
        functions: vec![
            instance_identity("signed", &signed),
            instance_identity("unsigned", &unsigned),
        ],
    };
    let vi = instance_value(i, vec![Value::Bool(true)]);
    let vu = instance_value(u, vec![Value::Bool(true)]);
    assert_eq!(
        execute(&p, "signed", std::slice::from_ref(&vi), 100),
        Outcome::Returned(vi.clone())
    );
    trapped(
        execute(&p, "signed", &[vu], 100),
        "record argument type mismatch",
    );
    // A caller cannot pass a structurally identical but distinct nominal
    // concrete instantiation straight to the wrong helper.
    let mut caller = fun(b(true));
    caller.locals = vec![local("result", signed.clone())];
    caller.blocks[0].statements = vec![Statement::Call {
        dest: 0,
        function: "signed".into(),
        args: vec![e(unsigned, E::Record(vec![b(true)]))],
    }];
    let mut bad = p;
    bad.functions.push(caller);
    trapped(
        execute(&bad, "run", &[], 100),
        "call argument type mismatch",
    );
}
#[test]
fn heterogeneous_generic_aggregate_results_and_snapshots_copy_independently() {
    let ty = instance_record(
        "__rable_mono_4_Pair_i16_bool",
        vec![("left", Ty::I16), ("right", Ty::Bool)],
    );
    let ty2 = instance_record(
        "__rable_mono_4_Pair_bool_i16",
        vec![("left", Ty::Bool), ("right", Ty::I16)],
    );
    let pair = |n, flag| e(ty.clone(), E::Record(vec![e(Ty::I16, E::Int(n)), b(flag)]));
    let swap = |flag, n| e(ty2.clone(), E::Record(vec![b(flag), e(Ty::I16, E::Int(n))]));
    let helper = instance_identity("copy_pair", &ty);
    let helper2 = instance_identity("copy_swapped", &ty2);
    let mut caller = fun(op(
        Ty::I16,
        BinOp::Add,
        instance_field(&ty, E::Local(0), 0),
        instance_field(&ty2, E::Local(2), 1),
    ));
    caller.locals = vec![
        local("original", ty.clone()),
        local("copy", ty.clone()),
        local("other", ty2.clone()),
    ];
    caller.blocks[0].statements = vec![
        Statement::Assign {
            place: Place::Local(0),
            value: pair(-7, true),
        },
        Statement::Call {
            dest: 1,
            function: "copy_pair".into(),
            args: vec![e(ty.clone(), E::Local(0))],
        },
        Statement::Assign {
            place: Place::Local(1),
            value: pair(100, false),
        },
        Statement::Call {
            dest: 2,
            function: "copy_swapped".into(),
            args: vec![swap(false, 49)],
        },
    ];
    let p = Program {
        functions: vec![helper, helper2, caller],
    };
    assert_eq!(
        execute(&p, "run", &[], 1000),
        Outcome::Returned(Value::I16(42))
    );
    let mut bad = p;
    bad.functions[0].ensures[0] = op(
        Ty::Bool,
        BinOp::Eq,
        instance_field(&ty, E::Result, 0),
        e(Ty::I16, E::Int(123)),
    );
    trapped(
        execute(&bad, "run", &[], 1000),
        "call copy_pair at block 0 statement 1: postcondition false",
    );
}

#[test]
fn explicit_named_entry_executes_without_process_main() {
    let mut helper = fun(int(42));
    helper.name = "calculation".into();
    helper.total = true;
    let mut entry = fun(loc(0));
    entry.name = "boot_value".into();
    entry.total = true;
    entry.verified = true;
    entry.locals = vec![local("result", Ty::I64)];
    entry.blocks[0].statements = vec![Statement::Call {
        function: "calculation".into(),
        args: vec![],
        dest: 0,
    }];
    entry
        .ensures
        .push(op(Ty::Bool, BinOp::Eq, e(Ty::I64, E::Result), int(42)));
    let mut other = fun(int(99));
    other.name = "unrelated".into();
    other.total = true;
    other.verified = true;
    let p = Program {
        functions: vec![helper, entry, other],
    };
    assert_eq!(
        execute(&p, "boot_value", &[], 1000),
        Outcome::Returned(Value::I64(42))
    );
    assert_eq!(
        execute(&p, "unrelated", &[], 1000),
        Outcome::Returned(Value::I64(99))
    );
    trapped(execute(&p, "main", &[], 1000), "no function named main");
}

// Generic functions are already concrete named MIR functions when they reach
// the reference interpreter. Exercise that boundary independently of source
// template expansion, then compare generated source examples in integration.
fn concrete_scalar_identity(name: &str, ty: Ty) -> Function {
    let mut f = fun(e(ty.clone(), E::Local(0)));
    f.name = name.into();
    f.total = true;
    f.verified = true;
    f.locals = vec![Local {
        name: "input".into(),
        ty: ty.clone(),
        mutable: false,
    }];
    f.params = vec![0];
    f.ensures = vec![op(
        Ty::Bool,
        BinOp::Eq,
        e(ty.clone(), E::Result),
        e(ty, E::Old(0)),
    )];
    f
}
#[test]
fn explicit_generic_identity_instances_have_independent_typed_call_frames() {
    let signed = "__rable_mono_fn_8_identity_i16";
    let unsigned = "__rable_mono_fn_8_identity_u16";
    let boolean = "__rable_mono_fn_8_identity_bool";
    let p = Program {
        functions: vec![
            concrete_scalar_identity(signed, Ty::I16),
            concrete_scalar_identity(unsigned, Ty::U16),
            concrete_scalar_identity(boolean, Ty::Bool),
        ],
    };
    for (name, value) in [
        (signed, Value::I16(i16::MIN)),
        (signed, Value::I16(i16::MAX)),
        (unsigned, Value::U16(u16::MAX)),
        (boolean, Value::Bool(true)),
        (boolean, Value::Bool(false)),
    ] {
        assert_eq!(
            execute(&p, name, std::slice::from_ref(&value), 100),
            Outcome::Returned(value)
        );
    }
    trapped(
        execute(&p, signed, &[Value::U16(65535)], 100),
        "argument type mismatch",
    );
    trapped(
        execute(&p, unsigned, &[Value::I16(-1)], 100),
        "argument type mismatch",
    );
    trapped(
        execute(&p, boolean, &[Value::U8(1)], 100),
        "argument type mismatch",
    );

    let mut invalid = p.clone();
    invalid.functions[1].blocks[0].terminator = Terminator::Return(e(Ty::U16, E::Int(0)));
    // A concrete witness fails the incorrect instance's written contract.
    trapped(
        execute(&invalid, unsigned, &[Value::U16(65535)], 100),
        "postcondition false",
    );
    assert_eq!(
        execute(&invalid, signed, &[Value::I16(-1)], 100),
        Outcome::Returned(Value::I16(-1))
    );
    // Direct MIR needs the exact concrete signature at each call site.
    let mut caller = fun(e(Ty::I16, E::Local(0)));
    caller.locals.push(local("result", Ty::I16));
    caller.blocks[0].statements.push(Statement::Call {
        function: signed.into(),
        dest: 0,
        args: vec![e(Ty::U16, E::Int(1))],
    });
    let mut wrong = p;
    wrong.functions.push(caller);
    trapped(
        execute(&wrong, "run", &[], 100),
        "call argument type mismatch",
    );
}
#[test]
fn concrete_generic_helper_chain_runs_from_a_named_freestanding_wrapper() {
    let id = "__rable_mono_fn_8_identity_i16";
    let relay = "__rable_mono_fn_5_relay_i16";
    let identity = concrete_scalar_identity(id, Ty::I16);
    let mut next = concrete_scalar_identity(relay, Ty::I16);
    next.locals.push(local("out", Ty::I16));
    next.blocks[0].statements.push(Statement::Call {
        function: id.into(),
        dest: 1,
        args: vec![e(Ty::I16, E::Local(0))],
    });
    next.blocks[0].terminator = Terminator::Return(e(Ty::I16, E::Local(1)));
    let mut wrapper = fun(e(Ty::I64, E::Cast(Box::new(e(Ty::I16, E::Local(0))))));
    wrapper.name = "compute".into();
    wrapper.total = true;
    wrapper.verified = true;
    wrapper.locals.push(local("answer", Ty::I16));
    wrapper.blocks[0].statements.push(Statement::Call {
        function: relay.into(),
        dest: 0,
        args: vec![e(Ty::I16, E::Int(-42))],
    });
    wrapper.ensures = vec![op(Ty::Bool, BinOp::Eq, e(Ty::I64, E::Result), int(-42))];
    let p = Program {
        functions: vec![identity, next, wrapper],
    };
    assert_eq!(
        rable_mir::freestanding_entry(&p, "compute").unwrap().name,
        "compute"
    );
    assert!(rable_mir::freestanding_entry(&p, id).is_err());
    assert_eq!(
        execute(&p, "compute", &[], 1000),
        Outcome::Returned(Value::I64(-42))
    );
}
fn concrete_swap(name: &str, input: &Ty, output: &Ty) -> Function {
    let mut f = fun(e(
        output.clone(),
        E::Record(vec![
            instance_field(input, E::Local(0), 1),
            instance_field(input, E::Local(0), 0),
        ]),
    ));
    f.name = name.into();
    f.total = true;
    f.verified = true;
    f.locals = vec![Local {
        name: "p".into(),
        ty: input.clone(),
        mutable: false,
    }];
    f.params = vec![0];
    f.ensures = vec![
        op(
            Ty::Bool,
            BinOp::Eq,
            instance_field(output, E::Result, 0),
            instance_field(input, E::Old(0), 1),
        ),
        op(
            Ty::Bool,
            BinOp::Eq,
            instance_field(output, E::Result, 1),
            instance_field(input, E::Old(0), 0),
        ),
    ];
    f
}
#[test]
fn generic_pair_swap_returns_preserve_both_nominal_argument_orders() {
    let ab_name = "__rable_mono_4_Pair_i8_bool";
    let ba_name = "__rable_mono_4_Pair_bool_i8";
    let ab = instance_record(ab_name, vec![("left", Ty::I8), ("right", Ty::Bool)]);
    let ba = instance_record(ba_name, vec![("left", Ty::Bool), ("right", Ty::I8)]);
    let forward = "__rable_mono_fn_4_swap_i8_bool";
    let reverse = "__rable_mono_fn_4_swap_bool_i8";
    let first = concrete_swap(forward, &ab, &ba);
    let second = concrete_swap(reverse, &ba, &ab);
    let mut caller = fun(instance_field(&ab, E::Local(1), 0));
    caller.locals = vec![local("swapped", ba.clone()), local("roundtrip", ab.clone())];
    caller.blocks[0].statements = vec![
        Statement::Call {
            function: forward.into(),
            dest: 0,
            args: vec![e(
                ab.clone(),
                E::Record(vec![e(Ty::I8, E::Int(-7)), b(true)]),
            )],
        },
        Statement::Call {
            function: reverse.into(),
            dest: 1,
            args: vec![e(ba.clone(), E::Local(0))],
        },
        Statement::Assign {
            place: Place::Local(0),
            value: e(ba.clone(), E::Record(vec![b(false), e(Ty::I8, E::Int(42))])),
        },
    ];
    let p = Program {
        functions: vec![first, second, caller],
    };
    assert_eq!(
        execute(&p, "run", &[], 1000),
        Outcome::Returned(Value::I8(-7))
    );
    let value_ab = instance_value(ab_name, vec![Value::I8(-128), Value::Bool(true)]);
    let value_ba = instance_value(ba_name, vec![Value::Bool(true), Value::I8(-128)]);
    assert_eq!(
        execute(&p, forward, std::slice::from_ref(&value_ab), 1000),
        Outcome::Returned(value_ba.clone())
    );
    assert_eq!(
        execute(&p, reverse, std::slice::from_ref(&value_ba), 1000),
        Outcome::Returned(value_ab.clone())
    );
    trapped(
        execute(&p, forward, &[value_ba], 1000),
        "record argument type mismatch",
    );
    // Make exactly the reverse instance's postcondition false. Its nested
    // site must be identifiable without changing the forward contract.
    let mut wrong = p;
    wrong.functions[1].ensures[1] = b(false);
    trapped(
        execute(&wrong, "run", &[], 1000),
        "call __rable_mono_fn_4_swap_bool_i8 at block 0 statement 1: postcondition false",
    );
}

fn slice_read(result: Ty, base: Expr, start: Expr, len: Expr, index: Expr) -> Expr {
    e(
        result,
        E::SliceIndex {
            base: Box::new(base),
            start: Box::new(start),
            len: Box::new(len),
            index: Box::new(index),
        },
    )
}
fn logical_uint(n: i128) -> Expr {
    if n < 0 {
        op(Ty::U64, BinOp::Sub, uint(0), uint(-n))
    } else if n > i128::from(u64::MAX) {
        op(
            Ty::U64,
            BinOp::Add,
            uint(u64::MAX.into()),
            uint(n - i128::from(u64::MAX)),
        )
    } else {
        uint(n)
    }
}
fn slice_array() -> Expr {
    e(
        Ty::Array(Box::new(Ty::I64), 4),
        E::Array(vec![int(5), int(11), int(17), int(23)]),
    )
}
#[test]
fn logical_slice_math_guard_checks_interval_not_only_absolute_backing_index() {
    let backing = [5, 11, 17, 23];
    // Exhaustive independently evaluated small interval/access grid. Negative
    // values enter as mathematical u64 subtraction, not invalid literals.
    for start in -1..=5 {
        for len in -1..=5 {
            for index in -1..=5 {
                let valid = start >= 0
                    && len >= 0
                    && index >= 0
                    && start + len <= 4
                    && index < len
                    && start + index < 4;
                let expected = if valid {
                    backing[(start + index) as usize]
                } else {
                    0
                };
                let inspect = slice_read(
                    Ty::I64,
                    slice_array(),
                    logical_uint(start),
                    logical_uint(len),
                    logical_uint(index),
                );
                let mut f = fun(int(expected));
                f.ensures
                    .push(op(Ty::Bool, BinOp::Eq, e(Ty::I64, E::Result), inspect));
                let result = run(f, &[], 100);
                if valid {
                    assert_eq!(
                        result,
                        Outcome::Returned(Value::I64(expected.try_into().unwrap())),
                        "start={start} len={len} index={index}"
                    );
                } else {
                    trapped(result, "slice index out of bounds");
                }
            }
        }
    }
}

#[test]
fn mathematical_slice_address_never_wraps_at_machine_width() {
    let huge = i128::from(u64::MAX) + 1;
    for (start, len, index) in [
        (huge, 1, 0),
        (0, huge, 0),
        (1, 3, huge),
        (i128::from(u64::MAX), 2, 1),
    ] {
        let read = slice_read(
            Ty::I64,
            slice_array(),
            logical_uint(start),
            logical_uint(len),
            logical_uint(index),
        );
        let mut f = fun(int(0));
        f.requires.push(op(Ty::Bool, BinOp::Eq, read, int(0)));
        trapped(run(f, &[], 100), "slice index out of bounds");
    }
}
#[test]
fn malformed_logical_slice_annotations_and_runtime_nodes_fail_before_execution() {
    let good = slice_read(Ty::I64, slice_array(), uint(1), uint(2), uint(0));
    trapped(
        run(fun(good.clone()), &[], 100),
        "logical slice index outside specification",
    );
    let mut unreachable = fun(int(42));
    unreachable.blocks.push(block(Terminator::Return(good)));
    trapped(
        run(unreachable, &[], 100),
        "logical slice index outside specification",
    );
    let bad = [
        slice_read(Ty::I16, slice_array(), uint(1), uint(2), uint(0)),
        slice_read(Ty::I64, slice_array(), int(1), uint(2), uint(0)),
        slice_read(Ty::I64, slice_array(), uint(1), int(2), uint(0)),
        slice_read(Ty::I64, slice_array(), uint(1), uint(2), int(0)),
        slice_read(Ty::I64, int(1), uint(1), uint(2), uint(0)),
        slice_read(
            Ty::Array(Box::new(Ty::I64), 1),
            e(
                Ty::Array(Box::new(Ty::Array(Box::new(Ty::I64), 1)), 1),
                E::Array(vec![]),
            ),
            uint(0),
            uint(1),
            uint(0),
        ),
    ];
    for bad in bad {
        let mut f = fun(int(0));
        // Dead right operand is not evaluated, but malformed annotations in
        // it must still be rejected structurally.
        f.requires.push(op(
            Ty::Bool,
            BinOp::Or,
            b(true),
            op(Ty::Bool, BinOp::Eq, bad.clone(), bad),
        ));
        trapped(run(f, &[], 100), "slice index type mismatch");
    }
}
#[test]
fn logical_slice_old_backing_snapshot_and_lazy_guard_preserve_meaning() {
    let a = Ty::Array(Box::new(Ty::I64), 4);
    let at = |base| slice_read(Ty::I64, e(a.clone(), base), uint(1), uint(1), uint(0));
    let mut f = fun(e(
        Ty::I64,
        E::Index(Box::new(e(a.clone(), E::Local(0))), Box::new(uint(1))),
    ));
    f.locals = vec![local("data", a.clone())];
    f.params = vec![0];
    f.blocks[0].statements.push(Statement::Assign {
        place: Place::Index {
            local: 0,
            index: uint(1),
        },
        value: int(42),
    });
    f.ensures = vec![
        op(Ty::Bool, BinOp::Eq, at(E::Old(0)), int(11)),
        op(Ty::Bool, BinOp::Eq, at(E::Local(0)), e(Ty::I64, E::Result)),
        op(
            Ty::Bool,
            BinOp::Or,
            b(true),
            op(
                Ty::Bool,
                BinOp::Eq,
                slice_read(Ty::I64, e(a, E::Local(0)), uint(1), uint(1), uint(1)),
                int(17),
            ),
        ),
    ];
    let args = [Value::Array(vec![
        Value::I64(5),
        Value::I64(11),
        Value::I64(17),
        Value::I64(23),
    ])];
    assert_eq!(run(f, &args, 200), Outcome::Returned(Value::I64(42)));
}
#[test]
fn logical_slice_loop_invariant_uses_relative_index_and_guard_at_end() {
    let a = Ty::Array(Box::new(Ty::I64), 4);
    let start = e(Ty::U64, E::Local(1));
    let len = e(Ty::U64, E::Local(2));
    let i = e(Ty::U64, E::Local(3));
    let mut f = fun(loc(4));
    f.total = true;
    f.locals = vec![
        local("data", a.clone()),
        local("captured_start", Ty::U64),
        local("captured_len", Ty::U64),
        local("i", Ty::U64),
        local("sum", Ty::I64),
    ];
    f.params = vec![0];
    let running = op(Ty::Bool, BinOp::Lt, i.clone(), len.clone());
    let logical = slice_read(
        Ty::I64,
        e(a.clone(), E::Local(0)),
        start.clone(),
        len.clone(),
        i.clone(),
    );
    let guarded = op(
        Ty::Bool,
        BinOp::Or,
        op(Ty::Bool, BinOp::Ge, i.clone(), len.clone()),
        op(Ty::Bool, BinOp::Gt, logical.clone(), int(0)),
    );
    let addr = op(Ty::U64, BinOp::Add, start.clone(), i.clone());
    let load = e(
        Ty::I64,
        E::Index(Box::new(e(a, E::Local(0))), Box::new(addr)),
    );
    f.blocks = vec![
        block(Terminator::Goto(1)),
        block(Terminator::Branch {
            condition: running.clone(),
            then_block: 2,
            else_block: 3,
        }),
        block(Terminator::Goto(1)),
        block(Terminator::Return(loc(4))),
    ];
    f.blocks[0].statements = vec![
        Statement::Assign {
            place: Place::Local(1),
            value: uint(1),
        },
        Statement::Assign {
            place: Place::Local(2),
            value: uint(2),
        },
        Statement::Assign {
            place: Place::Local(3),
            value: uint(0),
        },
        Statement::Assign {
            place: Place::Local(4),
            value: int(0),
        },
    ];
    f.blocks[1].invariants = vec![guarded];
    f.blocks[1].decreases = Some(op(Ty::U64, BinOp::Sub, len, i.clone()));
    f.blocks[2].statements = vec![
        Statement::Check {
            id: 0,
            kind: CheckKind::Bounds,
            predicate: running,
            span: Span::default(),
        },
        Statement::Assign {
            place: Place::Local(4),
            value: op(Ty::I64, BinOp::Add, loc(4), load),
        },
        Statement::Assign {
            place: Place::Local(3),
            value: op(Ty::U64, BinOp::Add, i, uint(1)),
        },
    ];
    let args = [Value::Array(vec![
        Value::I64(0),
        Value::I64(5),
        Value::I64(6),
        Value::I64(0),
    ])];
    assert_eq!(
        run(f.clone(), &args, 1000),
        Outcome::Returned(Value::I64(11))
    );
    // An unguarded read at the terminal loop head is out of the slice
    // even though captured_start+i == 3 is a legal backing index.
    f.blocks[1].invariants = vec![op(Ty::Bool, BinOp::Ge, logical, int(0))];
    trapped(run(f, &args, 1000), "slice index out of bounds");
}

fn shared_array_ty(elem: Ty, n: usize) -> Ty {
    Ty::Ref {
        mutable: false,
        inner: Box::new(Ty::Array(Box::new(elem), n)),
    }
}
fn shared_deref(reference: &Ty, base: E) -> Expr {
    let Ty::Ref { inner, .. } = reference else {
        unreachable!()
    };
    e(
        inner.as_ref().clone(),
        E::Deref(Box::new(e(reference.clone(), base))),
    )
}
fn shared_at(reference: &Ty, base: E, index: Expr) -> Expr {
    let (elem, _, _) = reference.borrowed_array().unwrap();
    e(
        elem.clone(),
        E::Index(Box::new(shared_deref(reference, base)), Box::new(index)),
    )
}
fn share_local(ty: &Ty, id: usize) -> Expr {
    e(
        ty.clone(),
        E::Borrow {
            mutable: false,
            local: id,
        },
    )
}
fn shared_reader(reference: &Ty) -> Function {
    let (_, n) = reference.shared_array().unwrap();
    let mut f = fun(shared_at(reference, E::Local(0), e(Ty::U64, E::Local(1))));
    f.name = "read".into();
    f.total = true;
    f.locals = vec![
        Local {
            name: "r".into(),
            ty: reference.clone(),
            mutable: false,
        },
        Local {
            name: "i".into(),
            ty: Ty::U64,
            mutable: false,
        },
    ];
    f.params = vec![0, 1];
    f.requires = vec![op(
        Ty::Bool,
        BinOp::Lt,
        e(Ty::U64, E::Local(1)),
        uint(n as i128),
    )];
    f.ensures = vec![op(
        Ty::Bool,
        BinOp::Eq,
        e(f.ret.clone(), E::Result),
        shared_at(reference, E::Old(0), e(Ty::U64, E::Old(1))),
    )];
    f
}
#[test]
fn shared_array_forwarding_two_aliases_and_large_backing_use_immutable_snapshots() {
    let reference = shared_array_ty(Ty::I64, 32);
    let array = Ty::Array(Box::new(Ty::I64), 32);
    let reader = shared_reader(&reference);
    let mut both = fun(op(Ty::I64, BinOp::Add, loc(2), loc(3)));
    both.name = "both".into();
    both.total = true;
    both.locals = vec![
        Local {
            name: "a".into(),
            ty: reference.clone(),
            mutable: false,
        },
        Local {
            name: "b".into(),
            ty: reference.clone(),
            mutable: false,
        },
        local("first", Ty::I64),
        local("second", Ty::I64),
    ];
    both.params = vec![0, 1];
    both.blocks[0].statements = vec![
        Statement::Call {
            function: "read".into(),
            dest: 2,
            args: vec![e(reference.clone(), E::Local(0)), uint(31)],
        },
        Statement::Call {
            function: "read".into(),
            dest: 3,
            args: vec![e(reference.clone(), E::Local(1)), uint(31)],
        },
    ];
    both.ensures = vec![op(
        Ty::Bool,
        BinOp::Eq,
        e(Ty::I64, E::Result),
        op(
            Ty::I64,
            BinOp::Add,
            shared_at(&reference, E::Old(0), uint(31)),
            shared_at(&reference, E::Old(1), uint(31)),
        ),
    )];
    let mut caller = fun(op(
        Ty::I64,
        BinOp::Add,
        loc(1),
        e(
            Ty::I64,
            E::Index(Box::new(e(array.clone(), E::Local(0))), Box::new(uint(31))),
        ),
    ));
    caller.locals = vec![local("owner", array.clone()), local("sum", Ty::I64)];
    caller.blocks[0].statements = vec![
        Statement::Assign {
            place: Place::Local(0),
            value: e(
                array,
                E::Array((0..32).map(|i| int(if i == 31 { 17 } else { 0 })).collect()),
            ),
        },
        Statement::Call {
            function: "both".into(),
            dest: 1,
            args: vec![share_local(&reference, 0), share_local(&reference, 0)],
        },
        // Shared borrows cannot escape the call; replacing an owner afterward
        // does not change the result computed during the previous invocation.
        Statement::Assign {
            place: Place::Index {
                local: 0,
                index: uint(31),
            },
            value: int(8),
        },
    ];
    let p = Program {
        functions: vec![reader, both, caller],
    };
    assert_eq!(
        execute(&p, "run", &[], 1000),
        Outcome::Returned(Value::I64(42))
    );
    let data = Value::SharedArray((0..32).map(Value::I64).collect());
    assert_eq!(
        execute(&p, "read", &[data.clone(), Value::U64(31)], 1000),
        Outcome::Returned(Value::I64(31))
    );
    trapped(
        execute(&p, "read", &[data, Value::U64(32)], 1000),
        "precondition false",
    );
}
#[test]
fn dereference_copy_and_old_snapshot_do_not_alias_mutated_value_copy() {
    let reference = shared_array_ty(Ty::U8, 2);
    let array = Ty::Array(Box::new(Ty::U8), 2);
    let mut f = fun(e(array.clone(), E::Local(1)));
    f.name = "copy".into();
    f.total = true;
    f.locals = vec![
        Local {
            name: "input".into(),
            ty: reference.clone(),
            mutable: false,
        },
        local("copied", array.clone()),
    ];
    f.params = vec![0];
    f.blocks[0].statements = vec![
        Statement::Assign {
            place: Place::Local(1),
            value: shared_deref(&reference, E::Local(0)),
        },
        Statement::Assign {
            place: Place::Index {
                local: 1,
                index: uint(1),
            },
            value: e(Ty::U8, E::Int(42)),
        },
    ];
    f.ensures = vec![
        op(
            Ty::Bool,
            BinOp::Eq,
            shared_at(&reference, E::Local(0), uint(1)),
            shared_at(&reference, E::Old(0), uint(1)),
        ),
        op(
            Ty::Bool,
            BinOp::Eq,
            e(
                Ty::U8,
                E::Index(Box::new(e(array.clone(), E::Result)), Box::new(uint(0))),
            ),
            shared_at(&reference, E::Old(0), uint(0)),
        ),
    ];
    let input = Value::SharedArray(vec![Value::U8(7), Value::U8(17)]);
    let p = Program { functions: vec![f] };
    assert_eq!(
        execute(&p, "copy", std::slice::from_ref(&input), 1000),
        Outcome::Returned(Value::Array(vec![Value::U8(7), Value::U8(42)]))
    );
    trapped(
        execute(
            &p,
            "copy",
            &[Value::Array(vec![Value::U8(7), Value::U8(17)])],
            1000,
        ),
        "argument type mismatch",
    );
    trapped(
        execute(&p, "copy", &[Value::SharedArray(vec![Value::U8(7)])], 1000),
        "shared array argument shape mismatch",
    );
    trapped(
        execute(
            &p,
            "copy",
            &[Value::SharedArray(vec![Value::I8(7), Value::U8(17)])],
            1000,
        ),
        "argument type mismatch",
    );
}
#[test]
fn shared_reference_malformed_escapes_writes_and_borrows_are_rejected() {
    let r = shared_array_ty(Ty::I64, 1);
    let a = Ty::Array(Box::new(Ty::I64), 1);
    let mut f = fun(int(0));
    f.total = true;
    f.locals.push(local("not_param", r.clone()));
    trapped(
        run(f, &[], 100),
        "shared references must be immutable parameters",
    );
    let mut f = shared_reader(&r);
    f.locals[0].mutable = true;
    trapped(
        execute(&Program { functions: vec![f] }, "read", &[], 100),
        "shared references must be immutable parameters",
    );
    let mut f = shared_reader(&r);
    f.blocks[0].statements.push(Statement::Assign {
        place: Place::Index {
            local: 0,
            index: uint(0),
        },
        value: int(1),
    });
    trapped(
        execute(&Program { functions: vec![f] }, "read", &[], 100),
        "assignment to callee parameter",
    );
    let mut f = shared_reader(&r);
    f.blocks[0].terminator = Terminator::Return(e(
        Ty::I64,
        E::Index(
            Box::new(e(a.clone(), E::Deref(Box::new(share_local(&r, 0))))),
            Box::new(uint(0)),
        ),
    ));
    trapped(
        execute(&Program { functions: vec![f] }, "read", &[], 100),
        "shared reference value escapes permitted use",
    );
    let mut f = shared_reader(&r);
    f.requires.push(op(
        Ty::Bool,
        BinOp::Eq,
        e(r.clone(), E::Local(0)),
        e(r.clone(), E::Local(0)),
    ));
    trapped(
        execute(&Program { functions: vec![f] }, "read", &[], 100),
        "shared reference value escapes permitted use",
    );
    let mut caller = fun(loc(1));
    caller.locals = vec![local("owner", a.clone()), local("result", Ty::I64)];
    caller.blocks[0].statements = vec![Statement::Call {
        dest: 1,
        function: "read".into(),
        args: vec![share_local(&r, 0), uint(0)],
    }];
    let mut p = Program {
        functions: vec![shared_reader(&r), caller],
    };
    trapped(
        execute(&p, "run", &[], 100),
        "uninitialized shared array owner",
    );
    if let Statement::Call { args, .. } = &mut p.functions[1].blocks[0].statements[0] {
        args[0].kind = E::Borrow {
            mutable: true,
            local: 0,
        };
    }
    trapped(execute(&p, "run", &[], 100), "invalid shared array borrow");
    let mut f = fun(share_local(&r, 0));
    f.total = true;
    f.locals.push(local("owner", a));
    trapped(run(f, &[], 100), "unsupported function result");
}

#[test]
fn shared_reference_abi_counts_pointer_not_backing_cells() {
    let r = shared_array_ty(Ty::U8, 256);
    let make = |count: usize| {
        let mut f = fun(int(42));
        f.total = true;
        f.name = "many".into();
        f.locals = (0..count)
            .map(|i| Local {
                name: format!("r{i}"),
                ty: r.clone(),
                mutable: false,
            })
            .collect();
        f.params = (0..count).collect();
        let data = Value::SharedArray(vec![Value::U8(0); 256]);
        (Program { functions: vec![f] }, vec![data; count])
    };
    let (p, args) = make(32);
    assert_eq!(
        execute(&p, "many", &args, 1000),
        Outcome::Returned(Value::I64(42))
    );
    let (p, args) = make(33);
    trapped(
        execute(&p, "many", &args, 1000),
        "call ABI word limit exceeded",
    );
    let mut f = fun(int(0));
    f.total = true;
    f.locals = vec![Local {
        name: "too_big".into(),
        ty: shared_array_ty(Ty::U8, 257),
        mutable: false,
    }];
    f.params = vec![0];
    trapped(run(f, &[], 100), "unsupported shared reference shape");
    let mut f = fun(int(0));
    f.total = true;
    f.locals = vec![local("nested", Ty::Array(Box::new(r), 0))];
    trapped(run(f, &[], 100), "nested references unsupported");
}

fn exclusive_ty(elem: Ty, n: usize) -> Ty {
    Ty::Ref {
        mutable: true,
        inner: Box::new(Ty::Array(Box::new(elem), n)),
    }
}
fn borrow_exclusive(ty: &Ty, id: usize) -> Expr {
    e(
        ty.clone(),
        E::Borrow {
            mutable: true,
            local: id,
        },
    )
}
fn immutable(name: &str, ty: Ty) -> Local {
    Local {
        name: name.into(),
        ty,
        mutable: false,
    }
}
fn array_at(array: Ty, id: usize, index: usize) -> Expr {
    let Ty::Array(elem, _) = &array else {
        unreachable!()
    };
    e(
        elem.as_ref().clone(),
        E::Index(
            Box::new(e(array.clone(), E::Local(id))),
            Box::new(uint(index as i128)),
        ),
    )
}
fn effect_writer(reference: &Ty) -> Function {
    let mut f = fun(shared_at(reference, E::Old(0), uint(0)));
    // Runtime return cannot inspect old; copy the current value first.
    f.name = "write".into();
    f.total = true;
    f.locals = vec![immutable("r", reference.clone()), local("prior", Ty::I64)];
    f.params = vec![0];
    f.blocks[0].statements = vec![
        Statement::Assign {
            place: Place::Local(1),
            value: shared_at(reference, E::Local(0), uint(0)),
        },
        Statement::Assign {
            place: Place::DerefIndex {
                local: 0,
                index: uint(0),
            },
            value: int(42),
        },
    ];
    f.blocks[0].terminator = Terminator::Return(loc(1));
    f.ensures = vec![
        op(
            Ty::Bool,
            BinOp::Eq,
            shared_at(reference, E::Local(0), uint(0)),
            int(42),
        ),
        op(
            Ty::Bool,
            BinOp::Eq,
            e(Ty::I64, E::Result),
            shared_at(reference, E::Old(0), uint(0)),
        ),
        op(
            Ty::Bool,
            BinOp::Eq,
            shared_at(reference, E::Local(0), uint(1)),
            shared_at(reference, E::Old(0), uint(1)),
        ),
    ];
    f
}
fn two_cell_owner(array: &Ty, id: usize, first: i128, second: i128) -> Statement {
    Statement::Assign {
        place: Place::Local(id),
        value: e(array.clone(), E::Array(vec![int(first), int(second)])),
    }
}
#[test]
fn exclusive_writeback_and_forwarded_nested_old_snapshots_are_exact() {
    let r = exclusive_ty(Ty::I64, 2);
    let array = Ty::Array(Box::new(Ty::I64), 2);
    let mut relay = fun(loc(1));
    relay.name = "relay".into();
    relay.total = true;
    relay.locals = vec![immutable("r", r.clone()), local("prior", Ty::I64)];
    relay.params = vec![0];
    relay.blocks[0].statements = vec![Statement::Call {
        dest: 1,
        function: "write".into(),
        args: vec![e(r.clone(), E::Local(0))],
    }];
    relay.ensures = effect_writer(&r).ensures;
    let mut caller = fun(op(
        Ty::I64,
        BinOp::Add,
        loc(1),
        array_at(array.clone(), 0, 0),
    ));
    caller.locals = vec![local("owner", array.clone()), local("prior", Ty::I64)];
    caller.blocks[0].statements = vec![
        two_cell_owner(&array, 0, 9, 17),
        Statement::Call {
            dest: 1,
            function: "relay".into(),
            args: vec![borrow_exclusive(&r, 0)],
        },
    ];
    let mut p = Program {
        functions: vec![effect_writer(&r), relay, caller],
    };
    assert_eq!(
        execute(&p, "run", &[], 1000),
        Outcome::Returned(Value::I64(51))
    );
    let input = Value::ExclusiveArray(vec![Value::I64(11), Value::I64(17)]);
    assert_eq!(
        execute(&p, "relay", std::slice::from_ref(&input), 1000),
        Outcome::Returned(Value::I64(11))
    );
    trapped(
        execute(
            &p,
            "relay",
            &[Value::SharedArray(vec![Value::I64(11), Value::I64(17)])],
            1000,
        ),
        "argument type mismatch",
    );
    trapped(
        execute(
            &p,
            "relay",
            &[Value::ExclusiveArray(vec![Value::I64(11)])],
            1000,
        ),
        "argument shape mismatch",
    );
    trapped(
        execute(
            &p,
            "relay",
            &[Value::ExclusiveArray(vec![Value::U64(11), Value::I64(17)])],
            1000,
        ),
        "argument type mismatch",
    );
    p.functions[0].ensures[0] = op(
        Ty::Bool,
        BinOp::Eq,
        shared_at(&r, E::Local(0), uint(0)),
        int(9),
    );
    trapped(
        execute(&p, "run", &[], 1000),
        "call relay at block 0 statement 1: call write at block 0 statement 0: postcondition false",
    );
}
#[test]
fn exclusive_mutation_preserves_value_copy_and_unrelated_owners() {
    let r = exclusive_ty(Ty::I64, 2);
    let array = Ty::Array(Box::new(Ty::I64), 2);
    let mut f = fun(op(
        Ty::I64,
        BinOp::Add,
        array_at(array.clone(), 2, 0),
        array_at(array.clone(), 3, 0),
    ));
    f.name = "two".into();
    f.total = true;
    f.params = vec![0, 1];
    f.locals = vec![
        immutable("a", r.clone()),
        immutable("b", r.clone()),
        local("copy_a", array.clone()),
        local("copy_b", array.clone()),
    ];
    f.blocks[0].statements = vec![
        Statement::Assign {
            place: Place::Local(2),
            value: shared_deref(&r, E::Local(0)),
        },
        Statement::Assign {
            place: Place::Local(3),
            value: shared_deref(&r, E::Local(1)),
        },
        Statement::Assign {
            place: Place::DerefIndex {
                local: 0,
                index: uint(0),
            },
            value: int(12),
        },
        Statement::Assign {
            place: Place::DerefIndex {
                local: 1,
                index: uint(1),
            },
            value: int(42),
        },
    ];
    f.ensures = vec![
        op(
            Ty::Bool,
            BinOp::Eq,
            shared_at(&r, E::Local(0), uint(0)),
            int(12),
        ),
        op(
            Ty::Bool,
            BinOp::Eq,
            shared_at(&r, E::Local(1), uint(1)),
            int(42),
        ),
        op(
            Ty::Bool,
            BinOp::Eq,
            shared_at(&r, E::Local(0), uint(1)),
            shared_at(&r, E::Old(0), uint(1)),
        ),
        op(
            Ty::Bool,
            BinOp::Eq,
            shared_at(&r, E::Local(1), uint(0)),
            shared_at(&r, E::Old(1), uint(0)),
        ),
    ];
    let mut caller = fun(op(
        Ty::I64,
        BinOp::Add,
        op(Ty::I64, BinOp::Add, loc(2), array_at(array.clone(), 0, 0)),
        array_at(array.clone(), 1, 1),
    ));
    caller.locals = vec![
        local("a", array.clone()),
        local("b", array.clone()),
        local("result", Ty::I64),
    ];
    caller.blocks[0].statements = vec![
        two_cell_owner(&array, 0, 2, 3),
        two_cell_owner(&array, 1, 7, 9),
        Statement::Call {
            dest: 2,
            function: "two".into(),
            args: vec![borrow_exclusive(&r, 0), borrow_exclusive(&r, 1)],
        },
    ];
    let mut p = Program {
        functions: vec![f, caller],
    };
    assert_eq!(
        execute(&p, "run", &[], 1000),
        Outcome::Returned(Value::I64(63))
    );
    // A weak postcondition does not change operational effect semantics.
    p.functions[0].ensures.clear();
    assert_eq!(
        execute(&p, "run", &[], 1000),
        Outcome::Returned(Value::I64(63))
    );
    p.functions[1].ensures = vec![op(
        Ty::Bool,
        BinOp::Eq,
        array_at(array.clone(), 0, 0),
        int(2),
    )];
    trapped(execute(&p, "run", &[], 1000), "postcondition false");
    // Duplicate exclusive owners fail even if the call is unreachable.
    if let Statement::Call { args, .. } = &mut p.functions[1].blocks[0].statements[2] {
        args[1] = borrow_exclusive(&r, 0);
    }
    p.functions[1].entry = 1;
    p.functions[1]
        .blocks
        .push(block(Terminator::Return(int(0))));
    trapped(
        execute(&p, "run", &[], 1000),
        "exclusive reference call argument aliases",
    );
}
#[test]
fn shared_exclusive_conflicts_and_dead_reference_store_are_rejected() {
    let r = exclusive_ty(Ty::I64, 2);
    let shared = shared_array_ty(Ty::I64, 2);
    let array = Ty::Array(Box::new(Ty::I64), 2);
    let mut f = effect_writer(&r);
    f.locals.push(immutable("observer", shared.clone()));
    f.params.push(2);
    let mut caller = fun(loc(1));
    caller.locals = vec![local("owner", array.clone()), local("result", Ty::I64)];
    caller.blocks[0].statements = vec![
        two_cell_owner(&array, 0, 1, 2),
        Statement::Call {
            dest: 1,
            function: "write".into(),
            args: vec![borrow_exclusive(&r, 0), share_local(&shared, 0)],
        },
    ];
    trapped(
        execute(
            &Program {
                functions: vec![f.clone(), caller.clone()],
            },
            "run",
            &[],
            1000,
        ),
        "exclusive reference call argument aliases",
    );
    f.blocks.push(block(Terminator::Return(int(0))));
    f.blocks[1].statements.push(Statement::Assign {
        place: Place::DerefIndex {
            local: 2,
            index: uint(0),
        },
        value: int(3),
    });
    trapped(
        execute(&Program { functions: vec![f] }, "write", &[], 1000),
        "exclusive reference store type mismatch",
    );
    // Duplicate exclusive forwarding has the same origin even without Borrow.
    let mut g = effect_writer(&r);
    g.name = "relay".into();
    g.locals.push(local("out", Ty::I64));
    let mut two = effect_writer(&r);
    two.locals.push(immutable("second", r.clone()));
    two.params.push(2);
    g.blocks[0].statements.push(Statement::Call {
        dest: 2,
        function: "write".into(),
        args: vec![e(r.clone(), E::Local(0)), e(r.clone(), E::Local(0))],
    });
    trapped(
        execute(
            &Program {
                functions: vec![two, g],
            },
            "relay",
            &[],
            1000,
        ),
        "exclusive reference call argument aliases",
    );
    let mut direct = effect_writer(&r);
    direct.blocks[0].statements[1] = Statement::Assign {
        place: Place::DerefIndex {
            local: 0,
            index: uint(2),
        },
        value: int(42),
    };
    trapped(
        execute(
            &Program {
                functions: vec![direct],
            },
            "write",
            &[Value::ExclusiveArray(vec![Value::I64(1), Value::I64(2)])],
            1000,
        ),
        "index out of bounds",
    );
    if let Statement::Call { args, .. } = &mut caller.blocks[0].statements[1] {
        args.pop();
    }
    caller.locals[0].mutable = false;
    trapped(
        execute(
            &Program {
                functions: vec![effect_writer(&r), caller],
            },
            "run",
            &[],
            1000,
        ),
        "invalid shared array borrow",
    );
}
#[test]
fn exclusive_loop_invariant_observes_post_writeback_and_original_entry_state() {
    let r = exclusive_ty(Ty::I64, 2);
    let mut f = fun(shared_at(&r, E::Local(0), uint(0)));
    f.name = "loop_write".into();
    f.total = true;
    f.params = vec![0];
    f.locals = vec![immutable("r", r.clone()), local("i", Ty::I64)];
    f.blocks = vec![
        block(Terminator::Goto(1)),
        block(Terminator::Branch {
            condition: op(Ty::Bool, BinOp::Lt, loc(1), int(3)),
            then_block: 2,
            else_block: 3,
        }),
        block(Terminator::Goto(1)),
        block(Terminator::Return(shared_at(&r, E::Local(0), uint(0)))),
    ];
    f.blocks[0].statements.push(Statement::Assign {
        place: Place::Local(1),
        value: int(0),
    });
    f.blocks[1].invariants.push(op(
        Ty::Bool,
        BinOp::Eq,
        shared_at(&r, E::Local(0), uint(0)),
        op(
            Ty::I64,
            BinOp::Add,
            shared_at(&r, E::Old(0), uint(0)),
            loc(1),
        ),
    ));
    f.blocks[2].statements = vec![
        Statement::Assign {
            place: Place::DerefIndex {
                local: 0,
                index: uint(0),
            },
            value: op(
                Ty::I64,
                BinOp::Add,
                shared_at(&r, E::Local(0), uint(0)),
                int(1),
            ),
        },
        Statement::Assign {
            place: Place::Local(1),
            value: op(Ty::I64, BinOp::Add, loc(1), int(1)),
        },
    ];
    let input = Value::ExclusiveArray(vec![Value::I64(9), Value::I64(3)]);
    let p = Program {
        functions: vec![f.clone()],
    };
    assert_eq!(
        execute(&p, "loop_write", std::slice::from_ref(&input), 1000),
        Outcome::Returned(Value::I64(12))
    );
    assert_eq!(
        execute(&p, "loop_write", std::slice::from_ref(&input), 8),
        Outcome::StepLimit
    );
    f.blocks[2].statements[0] = Statement::Assign {
        place: Place::DerefIndex {
            local: 0,
            index: uint(0),
        },
        value: int(42),
    };
    trapped(
        execute(
            &Program { functions: vec![f] },
            "loop_write",
            &[input],
            1000,
        ),
        "loop invariant false",
    );
}

#[test]
fn unit_procedure_returns_canonical_value_and_forwards_exclusive_effects() {
    let r = exclusive_ty(Ty::I64, 2);
    let array = Ty::Array(Box::new(Ty::I64), 2);
    let mut setter = effect_writer(&r);
    setter.ret = Ty::Unit;
    setter.blocks[0].terminator = Terminator::Return(e(Ty::Unit, E::Unit));
    setter.ensures.remove(1); // Unit is not the previous scalar result.
    let mut forward = fun(e(Ty::Unit, E::Local(1)));
    forward.name = "forward".into();
    forward.total = true;
    forward.locals = vec![immutable("r", r.clone()), local("done", Ty::Unit)];
    forward.params = vec![0];
    forward.blocks[0].statements = vec![Statement::Call {
        dest: 1,
        function: "write".into(),
        args: vec![e(r.clone(), E::Local(0))],
    }];
    forward.ensures = setter.ensures.clone();
    let mut caller = fun(array_at(array.clone(), 0, 0));
    caller.locals = vec![local("owner", array.clone()), local("ignored", Ty::Unit)];
    caller.blocks[0].statements = vec![
        two_cell_owner(&array, 0, 7, 9),
        Statement::Call {
            dest: 1,
            function: "forward".into(),
            args: vec![borrow_exclusive(&r, 0)],
        },
    ];
    let mut p = Program {
        functions: vec![setter, forward, caller],
    };
    assert_eq!(
        execute(&p, "run", &[], 1000),
        Outcome::Returned(Value::I64(42))
    );
    assert_eq!(
        execute(
            &p,
            "forward",
            &[Value::ExclusiveArray(vec![Value::I64(7), Value::I64(9)])],
            1000
        ),
        Outcome::Returned(Value::Unit),
    );
    // A unit procedure still checks its postcondition against the current
    // mutable referent, even when the ordinary result is discarded.
    p.functions[0].ensures[0] = b(false);
    trapped(
        execute(&p, "run", &[], 1000),
        "call forward at block 0 statement 1: call write at block 0 statement 0: postcondition false",
    );
}
#[test]
fn unit_parameters_and_incompatible_result_destinations_remain_unsupported() {
    let mut procedure = fun(e(Ty::Unit, E::Unit));
    procedure.name = "procedure".into();
    procedure.total = true;
    let mut caller = fun(int(42));
    caller.locals = vec![local("done", Ty::Unit)];
    caller.blocks[0].statements = vec![Statement::Call {
        dest: 0,
        function: "procedure".into(),
        args: vec![],
    }];
    let mut p = Program {
        functions: vec![procedure, caller],
    };
    assert_eq!(
        execute(&p, "run", &[], 100),
        Outcome::Returned(Value::I64(42))
    );
    p.functions[1].locals[0].ty = Ty::I64;
    trapped(
        execute(&p, "run", &[], 100),
        "call destination type mismatch",
    );
    p.functions[0].locals.push(immutable("arg", Ty::Unit));
    p.functions[0].params = vec![0];
    p.functions[1].locals[0].ty = Ty::Unit;
    if let Statement::Call { args, .. } = &mut p.functions[1].blocks[0].statements[0] {
        args.push(e(Ty::Unit, E::Unit));
    }
    trapped(
        execute(&p, "run", &[], 100),
        "unit parameter ABI is unsupported",
    );
    trapped(
        execute(&p, "procedure", &[Value::Unit], 100),
        "unit parameter ABI is unsupported",
    );
}

fn shared_slice_ty(element: Ty) -> Ty {
    Ty::Ref {
        mutable: false,
        inner: Box::new(Ty::Slice(Box::new(element))),
    }
}
fn dynamic_at(reference: &Ty, base: E, index: Expr) -> Expr {
    e(
        reference.borrowed_slice().unwrap().0.clone(),
        E::Index(Box::new(shared_deref(reference, base)), Box::new(index)),
    )
}
fn dynamic_len(reference: &Ty, base: E) -> Expr {
    e(Ty::U64, E::Len(Box::new(shared_deref(reference, base))))
}
fn slice_borrow(reference: &Ty, local: usize, start: Expr, len: Expr) -> Expr {
    e(
        reference.clone(),
        E::BorrowSlice {
            local,
            start: Box::new(start),
            len: Box::new(len),
        },
    )
}
fn dynamic_reader(reference: &Ty) -> Function {
    let i = e(Ty::U64, E::Local(1));
    let mut f = fun(dynamic_at(reference, E::Local(0), i.clone()));
    f.name = "read_slice".into();
    f.total = true;
    f.locals = vec![immutable("r", reference.clone()), immutable("i", Ty::U64)];
    f.params = vec![0, 1];
    f.requires = vec![op(
        Ty::Bool,
        BinOp::Lt,
        i.clone(),
        dynamic_len(reference, E::Local(0)),
    )];
    f.ensures = vec![
        op(
            Ty::Bool,
            BinOp::Eq,
            e(f.ret.clone(), E::Result),
            dynamic_at(reference, E::Old(0), i),
        ),
        op(
            Ty::Bool,
            BinOp::Eq,
            dynamic_len(reference, E::Local(0)),
            dynamic_len(reference, E::Old(0)),
        ),
    ];
    f
}
#[test]
fn shared_slice_exact_active_values_and_boundaries_through_forwarded_calls() {
    let r = shared_slice_ty(Ty::I64);
    let read = dynamic_reader(&r);
    let mut forward = read.clone();
    forward.name = "forward_slice".into();
    forward.locals.push(local("result", Ty::I64));
    forward.blocks[0].statements = vec![Statement::Call {
        dest: 2,
        function: "read_slice".into(),
        args: vec![e(r.clone(), E::Local(0)), e(Ty::U64, E::Local(1))],
    }];
    forward.blocks[0].terminator = Terminator::Return(loc(2));
    let a = Ty::Array(Box::new(Ty::I64), 256);
    let mut caller = fun(loc(4));
    caller.locals = vec![
        local("start", Ty::U64),
        local("length", Ty::U64),
        local("index", Ty::U64),
        local("owner", a.clone()),
        local("result", Ty::I64),
    ];
    caller.params = vec![0, 1, 2];
    caller.blocks[0].statements = vec![
        Statement::Assign {
            place: Place::Local(3),
            value: e(a.clone(), E::Array((0..256).map(int).collect())),
        },
        Statement::Call {
            dest: 4,
            function: "forward_slice".into(),
            args: vec![
                slice_borrow(&r, 3, e(Ty::U64, E::Local(0)), e(Ty::U64, E::Local(1))),
                e(Ty::U64, E::Local(2)),
            ],
        },
    ];
    let mut p = Program {
        functions: vec![read, forward, caller],
    };
    for (start, len) in [(0, 1), (0, 64), (17, 34), (192, 64), (255, 1)] {
        for i in [0, len - 1] {
            assert_eq!(
                execute(
                    &p,
                    "run",
                    &[Value::U64(start), Value::U64(len), Value::U64(i)],
                    2000
                ),
                Outcome::Returned(Value::I64((start + i) as i64))
            );
        }
        // Index == len fails even if the absolute backing address happens
        // to be within the physical array.
        trapped(
            execute(
                &p,
                "run",
                &[Value::U64(start), Value::U64(len), Value::U64(len)],
                2000,
            ),
            "precondition false",
        );
    }
    for (start, len) in [(256, 1), (255, 2), (u64::MAX, 1), (1, u64::MAX)] {
        trapped(
            execute(
                &p,
                "run",
                &[Value::U64(start), Value::U64(len), Value::U64(0)],
                2000,
            ),
            "shared slice borrow extent out of bounds",
        );
    }
    trapped(
        execute(
            &p,
            "run",
            &[Value::U64(0), Value::U64(65), Value::U64(0)],
            2000,
        ),
        "shared slice length exceeds cap",
    );
    // Make the helper executable without an explicit precondition to exercise
    // intrinsic relative bounds and ensure the interpreter never wraps.
    p.functions[0].requires.clear();
    p.functions[1].requires.clear();
    trapped(
        execute(
            &p,
            "run",
            &[Value::U64(20), Value::U64(2), Value::U64(2)],
            2000,
        ),
        "shared slice index out of bounds",
    );
    trapped(
        execute(
            &p,
            "run",
            &[Value::U64(256), Value::U64(0), Value::U64(0)],
            2000,
        ),
        "shared slice index out of bounds",
    );
    trapped(
        execute(
            &p,
            "run",
            &[Value::U64(0), Value::U64(1), Value::U64(u64::MAX)],
            2000,
        ),
        "shared slice index out of bounds",
    );
    let values = Value::SharedSlice(vec![Value::I64(-301), Value::I64(5)]);
    assert_eq!(
        execute(&p, "forward_slice", &[values.clone(), Value::U64(0)], 1000),
        Outcome::Returned(Value::I64(-301))
    );
    trapped(
        execute(
            &p,
            "forward_slice",
            &[Value::SharedSlice(vec![Value::I64(0); 65]), Value::U64(0)],
            1000,
        ),
        "shared slice length exceeds cap",
    );
    trapped(
        execute(
            &p,
            "forward_slice",
            &[Value::SharedSlice(vec![Value::U64(0)]), Value::U64(0)],
            1000,
        ),
        "argument type mismatch",
    );
    trapped(
        execute(
            &p,
            "forward_slice",
            &[Value::SharedArray(vec![Value::I64(0)]), Value::U64(0)],
            1000,
        ),
        "unsupported shared reference shape",
    );
}
#[test]
fn shared_slice_empty_length_and_old_snapshot_allow_typed_aggregate_result() {
    let r = shared_slice_ty(Ty::Bool);
    let a = Ty::Array(Box::new(Ty::Bool), 0);
    let pair = Ty::Array(Box::new(Ty::U64), 2);
    let out = e(
        pair.clone(),
        E::Array(vec![dynamic_len(&r, E::Local(0)), uint(42)]),
    );
    let mut f = fun(out);
    f.name = "length_pair".into();
    f.total = true;
    f.locals = vec![immutable("r", r.clone())];
    f.params = vec![0];
    f.ensures = vec![op(
        Ty::Bool,
        BinOp::Eq,
        e(
            Ty::U64,
            E::Index(Box::new(e(pair.clone(), E::Result)), Box::new(uint(0))),
        ),
        dynamic_len(&r, E::Old(0)),
    )];
    let mut caller = fun(array_at(pair.clone(), 1, 1));
    caller.locals = vec![local("owner", a.clone()), local("out", pair)];
    caller.blocks[0].statements = vec![
        Statement::Assign {
            place: Place::Local(0),
            value: e(a, E::Array(vec![])),
        },
        Statement::Call {
            dest: 1,
            function: "length_pair".into(),
            args: vec![slice_borrow(&r, 0, uint(0), uint(0))],
        },
    ];
    let p = Program {
        functions: vec![f, caller],
    };
    assert_eq!(
        execute(&p, "run", &[], 1000),
        Outcome::Returned(Value::U64(42))
    );
    assert_eq!(
        execute(&p, "length_pair", &[Value::SharedSlice(vec![])], 1000),
        Outcome::Returned(Value::Array(vec![Value::U64(0), Value::U64(42)]))
    );
    assert_eq!(
        execute(
            &p,
            "length_pair",
            &[Value::SharedSlice(vec![Value::Bool(true); 64])],
            1000
        ),
        Outcome::Returned(Value::Array(vec![Value::U64(64), Value::U64(42)]))
    );
}
#[test]
fn shared_slice_math_relative_index_and_lazy_guards() {
    let r = shared_slice_ty(Ty::I64);
    let mut f = fun(int(42));
    f.name = "math".into();
    f.total = true;
    f.locals = vec![immutable("r", r.clone())];
    f.params = vec![0];
    let negative = op(Ty::U64, BinOp::Sub, uint(0), uint(1));
    let invalid = op(
        Ty::Bool,
        BinOp::Eq,
        dynamic_at(&r, E::Old(0), negative),
        int(42),
    );
    f.ensures = vec![op(Ty::Bool, BinOp::Or, b(true), invalid.clone())];
    let input = Value::SharedSlice(vec![Value::I64(42)]);
    assert_eq!(
        execute(
            &Program {
                functions: vec![f.clone()]
            },
            "math",
            std::slice::from_ref(&input),
            200
        ),
        Outcome::Returned(Value::I64(42))
    );
    f.ensures = vec![invalid];
    trapped(
        execute(&Program { functions: vec![f] }, "math", &[input], 200),
        "shared slice index out of bounds",
    );
}
#[test]
fn shared_slice_alias_conflicts_with_exclusive_owner_even_in_dead_calls() {
    let shared = shared_slice_ty(Ty::I64);
    let exclusive = exclusive_ty(Ty::I64, 2);
    let a = Ty::Array(Box::new(Ty::I64), 2);
    let mut f = effect_writer(&exclusive);
    f.locals.push(immutable("observer", shared.clone()));
    f.params.push(2);
    let mut caller = fun(loc(1));
    caller.locals = vec![local("owner", a.clone()), local("result", Ty::I64)];
    caller.blocks[0].statements = vec![
        two_cell_owner(&a, 0, 9, 17),
        Statement::Call {
            dest: 1,
            function: "write".into(),
            args: vec![
                borrow_exclusive(&exclusive, 0),
                slice_borrow(&shared, 0, uint(1), uint(1)),
            ],
        },
    ];
    let mut p = Program {
        functions: vec![f, caller],
    };
    trapped(
        execute(&p, "run", &[], 1000),
        "exclusive reference call argument aliases",
    );
    p.functions[1].entry = 1;
    p.functions[1]
        .blocks
        .push(block(Terminator::Return(int(0))));
    trapped(
        execute(&p, "run", &[], 1000),
        "exclusive reference call argument aliases",
    );
    // Shared-only aliases, including independent ranges into the same
    // owner, are valid and retain their distinct active contents.
    let mut f = fun(op(
        Ty::I64,
        BinOp::Add,
        dynamic_at(&shared, E::Local(0), uint(0)),
        dynamic_at(&shared, E::Local(1), uint(0)),
    ));
    f.name = "pair".into();
    f.total = true;
    f.locals = vec![
        immutable("left", shared.clone()),
        immutable("right", shared.clone()),
    ];
    f.params = vec![0, 1];
    p.functions[0] = f;
    p.functions[1].entry = 0;
    p.functions[1].blocks[0].statements[1] = Statement::Call {
        dest: 1,
        function: "pair".into(),
        args: vec![
            slice_borrow(&shared, 0, uint(0), uint(1)),
            slice_borrow(&shared, 0, uint(1), uint(1)),
        ],
    };
    assert_eq!(
        execute(&p, "run", &[], 1000),
        Outcome::Returned(Value::I64(26))
    );
}
#[test]
fn malformed_shared_slice_types_escapes_and_abi_shape_reject_before_execution() {
    let r = shared_slice_ty(Ty::U8);
    let slice = Ty::Slice(Box::new(Ty::U8));
    let mut f = dynamic_reader(&r);
    // Standalone replay cannot reinterpret unsized views as ordinary slots.
    f.locals.push(local("bad", slice.clone()));
    trapped(
        execute(&Program { functions: vec![f] }, "read_slice", &[], 100),
        "unsized shared slice local unsupported",
    );
    let mut f = dynamic_reader(&r);
    f.blocks
        .push(block(Terminator::Return(e(Ty::U8, E::Int(0)))));
    f.locals.push(local("ordinary", Ty::U64));
    f.blocks[1].statements.push(Statement::Assign {
        place: Place::Local(2),
        value: shared_deref(&r, E::Local(0)),
    });
    trapped(
        execute(&Program { functions: vec![f] }, "read_slice", &[], 100),
        "unsized shared slice value escapes index or length",
    );
    let mut f = dynamic_reader(&r);
    f.blocks.push(block(Terminator::Return(dynamic_at(
        &r,
        E::Local(0),
        int(0),
    ))));
    trapped(
        execute(&Program { functions: vec![f] }, "read_slice", &[], 100),
        "shared slice index type mismatch",
    );
    let mut f = dynamic_reader(&r);
    f.locals
        .push(local("nested", Ty::Array(Box::new(slice.clone()), 0)));
    trapped(
        execute(&Program { functions: vec![f] }, "read_slice", &[], 100),
        "nested unsized slices unsupported",
    );
    let mut f = dynamic_reader(&r);
    f.locals[0].ty = Ty::Ref {
        mutable: true,
        inner: Box::new(Ty::Slice(Box::new(Ty::Unit))),
    };
    trapped(
        execute(&Program { functions: vec![f] }, "read_slice", &[], 100),
        "unsupported shared reference shape",
    );
    // Dynamic shared reference ABI uses two machine words per parameter,
    // including empty slices, regardless of active length.
    for count in [16, 17] {
        let mut f = fun(int(42));
        f.name = "many".into();
        f.total = true;
        f.locals = (0..count)
            .map(|i| immutable(&format!("r{i}"), r.clone()))
            .collect();
        f.params = (0..count).collect();
        let outcome = execute(
            &Program { functions: vec![f] },
            "many",
            &vec![Value::SharedSlice(vec![]); count],
            100,
        );
        if count == 16 {
            assert_eq!(outcome, Outcome::Returned(Value::I64(42)));
        } else {
            trapped(outcome, "call ABI word limit exceeded");
        }
    }
    let mut f = fun(uint(0));
    f.name = "len".into();
    f.total = true;
    f.locals = vec![immutable("r", r.clone())];
    f.params = vec![0];
    let mut caller = fun(e(Ty::U64, E::Local(1)));
    caller.locals = vec![
        local("owner", Ty::Array(Box::new(Ty::U8), 2)),
        local("out", Ty::U64),
    ];
    caller.blocks[0].statements = vec![Statement::Call {
        dest: 1,
        function: "len".into(),
        args: vec![slice_borrow(&r, 0, uint(0), uint(1))],
    }];
    let mut p = Program {
        functions: vec![f, caller],
    };
    trapped(
        execute(&p, "run", &[], 100),
        "uninitialized shared slice owner",
    );
    p.functions[1].locals[0].ty = Ty::Array(Box::new(Ty::U8), 257);
    trapped(
        execute(&p, "run", &[], 100),
        "shared slice borrow owner type mismatch",
    );
    p.functions[1].locals[0].ty = Ty::Array(Box::new(Ty::Bool), 2);
    trapped(
        execute(&p, "run", &[], 100),
        "shared slice borrow owner type mismatch",
    );
}

fn exclusive_slice_ty(element: Ty) -> Ty {
    Ty::Ref {
        mutable: true,
        inner: Box::new(Ty::Slice(Box::new(element))),
    }
}
fn slice_store(local: usize, index: Expr, value: Expr) -> Statement {
    Statement::Assign {
        place: Place::DerefIndex { local, index },
        value,
    }
}
fn dynamic_writer(reference: &Ty, value: Expr) -> Function {
    let mut f = fun(e(Ty::Unit, E::Unit));
    f.name = "set_first".into();
    f.total = true;
    f.locals = vec![immutable("r", reference.clone())];
    f.params = vec![0];
    f.requires = vec![op(
        Ty::Bool,
        BinOp::Gt,
        dynamic_len(reference, E::Local(0)),
        uint(0),
    )];
    f.blocks[0].statements = vec![slice_store(0, uint(0), value.clone())];
    f.ensures = vec![
        op(
            Ty::Bool,
            BinOp::Eq,
            dynamic_len(reference, E::Local(0)),
            dynamic_len(reference, E::Old(0)),
        ),
        op(
            Ty::Bool,
            BinOp::Eq,
            dynamic_at(reference, E::Local(0), uint(0)),
            value,
        ),
    ];
    f
}
#[test]
fn exclusive_slice_writeback_captures_exact_coordinates_before_nested_mutation() {
    // The start and length expressions read the very cells which the
    // callee will overwrite. Writeback must not re-read those coordinates.
    let r = exclusive_slice_ty(Ty::U64);
    let array = Ty::Array(Box::new(Ty::U64), 4);
    let mut inner = dynamic_writer(&r, uint(42));
    inner.requires = vec![op(
        Ty::Bool,
        BinOp::Eq,
        dynamic_len(&r, E::Local(0)),
        uint(2),
    )];
    inner.blocks[0]
        .statements
        .push(slice_store(0, uint(1), uint(43)));
    inner.ensures.push(op(
        Ty::Bool,
        BinOp::Eq,
        dynamic_at(&r, E::Local(0), uint(1)),
        uint(43),
    ));
    let mut relay = fun(e(Ty::Unit, E::Local(1)));
    relay.name = "relay".into();
    relay.total = true;
    relay.locals = vec![immutable("r", r.clone()), local("done", Ty::Unit)];
    relay.params = vec![0];
    relay.requires = inner.requires.clone();
    relay.ensures = inner.ensures.clone();
    relay.ensures.push(op(
        Ty::Bool,
        BinOp::Eq,
        dynamic_at(&r, E::Old(0), uint(0)),
        uint(2),
    ));
    // This postcondition only holds for the caller's known entry values.
    relay.requires.push(op(
        Ty::Bool,
        BinOp::Eq,
        dynamic_at(&r, E::Local(0), uint(0)),
        uint(2),
    ));
    relay.blocks[0].statements.push(Statement::Call {
        dest: 1,
        function: "set_first".into(),
        args: vec![e(r.clone(), E::Local(0))],
    });
    let mut caller = fun(e(array.clone(), E::Local(0)));
    caller.total = true;
    caller.locals = vec![local("owner", array.clone()), local("done", Ty::Unit)];
    caller.blocks[0].statements = vec![
        Statement::Assign {
            place: Place::Local(0),
            value: e(
                array.clone(),
                E::Array(vec![uint(99), uint(2), uint(1), uint(77)]),
            ),
        },
        Statement::Call {
            dest: 1,
            function: "relay".into(),
            args: vec![slice_borrow(
                &r,
                0,
                array_at(array.clone(), 0, 2),
                array_at(array.clone(), 0, 1),
            )],
        },
    ];
    let mut p = Program {
        functions: vec![inner, relay, caller],
    };
    assert_eq!(
        execute(&p, "run", &[], 2000),
        Outcome::Returned(Value::Array(
            [99, 42, 43, 77].into_iter().map(Value::U64).collect()
        ))
    );
    p.functions[1].ensures[1] = op(
        Ty::Bool,
        BinOp::Eq,
        dynamic_at(&r, E::Local(0), uint(0)),
        dynamic_at(&r, E::Old(0), uint(0)),
    );
    assert_trap_chain(&p, "call relay at block 0 statement 1: postcondition false");
}
fn assert_trap_chain(p: &Program, message: &str) {
    trapped(execute(p, "run", &[], 3000), message);
}

#[test]
fn exclusive_slice_loop_writes_only_active_interval_and_preserves_old_length() {
    let r = exclusive_slice_ty(Ty::I16);
    let val = e(Ty::I16, E::Int(-301));
    let array = Ty::Array(Box::new(Ty::I16), 6);
    let mut fill = fun(e(Ty::Unit, E::Unit));
    fill.total = true;
    fill.name = "fill".into();
    fill.locals = vec![immutable("r", r.clone()), local("i", Ty::U64)];
    fill.params = vec![0];
    let i = e(Ty::U64, E::Local(1));
    fill.blocks = vec![
        block(Terminator::Goto(1)),
        block(Terminator::Branch {
            condition: op(Ty::Bool, BinOp::Lt, i.clone(), dynamic_len(&r, E::Local(0))),
            then_block: 2,
            else_block: 3,
        }),
        block(Terminator::Goto(1)),
        block(Terminator::Return(e(Ty::Unit, E::Unit))),
    ];
    fill.blocks[0].statements.push(Statement::Assign {
        place: Place::Local(1),
        value: uint(0),
    });
    fill.blocks[1].invariants = vec![
        op(Ty::Bool, BinOp::Le, i.clone(), dynamic_len(&r, E::Local(0))),
        op(
            Ty::Bool,
            BinOp::Eq,
            dynamic_len(&r, E::Local(0)),
            dynamic_len(&r, E::Old(0)),
        ),
    ];
    fill.blocks[2].statements = vec![
        slice_store(0, i.clone(), val),
        Statement::Assign {
            place: Place::Local(1),
            value: op(Ty::U64, BinOp::Add, i, uint(1)),
        },
    ];
    fill.ensures = vec![op(
        Ty::Bool,
        BinOp::Eq,
        dynamic_len(&r, E::Local(0)),
        dynamic_len(&r, E::Old(0)),
    )];
    let mut caller = fun(e(array.clone(), E::Local(2)));
    caller.total = true;
    caller.locals = vec![
        immutable("start", Ty::U64),
        immutable("len", Ty::U64),
        local("owner", array.clone()),
        local("done", Ty::Unit),
    ];
    caller.params = vec![0, 1];
    caller.blocks[0].statements = vec![
        Statement::Assign {
            place: Place::Local(2),
            value: e(
                array,
                E::Array((0..6).map(|v| e(Ty::I16, E::Int(v))).collect()),
            ),
        },
        Statement::Call {
            dest: 3,
            function: "fill".into(),
            args: vec![slice_borrow(
                &r,
                2,
                e(Ty::U64, E::Local(0)),
                e(Ty::U64, E::Local(1)),
            )],
        },
    ];
    let p = Program {
        functions: vec![fill, caller],
    };
    for start in 0..=6 {
        for len in 0..=6 - start {
            let expected = (0..6)
                .map(|i| {
                    Value::I16(if i >= start && i < start + len {
                        -301
                    } else {
                        i as i16
                    })
                })
                .collect();
            assert_eq!(
                execute(&p, "run", &[Value::U64(start), Value::U64(len)], 3000),
                Outcome::Returned(Value::Array(expected))
            );
        }
    }
    let input = Value::ExclusiveSlice(vec![Value::I16(1); 64]);
    assert_eq!(
        execute(&p, "fill", &[input], 10000),
        Outcome::Returned(Value::Unit)
    );
    assert_eq!(
        execute(&p, "fill", &[Value::ExclusiveSlice(vec![])], 10000),
        Outcome::Returned(Value::Unit)
    );
}
#[test]
fn exclusive_slice_relative_bounds_cap_and_exact_value_mode() {
    let r = exclusive_slice_ty(Ty::U8);
    let mut f = dynamic_writer(&r, e(Ty::U8, E::Int(42)));
    f.requires.clear();
    let a = Ty::Array(Box::new(Ty::U8), 256);
    let mut caller = fun(e(
        Ty::U8,
        E::Index(
            Box::new(e(a.clone(), E::Local(2))),
            Box::new(e(Ty::U64, E::Local(0))),
        ),
    ));
    caller.locals = vec![
        local("start", Ty::U64),
        local("len", Ty::U64),
        local("owner", a.clone()),
        local("done", Ty::Unit),
    ];
    caller.params = vec![0, 1];
    caller.blocks[0].statements = vec![
        Statement::Assign {
            place: Place::Local(2),
            value: e(
                a,
                E::Array((0..256).map(|v| e(Ty::U8, E::Int(v))).collect()),
            ),
        },
        Statement::Call {
            dest: 3,
            function: "set_first".into(),
            args: vec![slice_borrow(
                &r,
                2,
                e(Ty::U64, E::Local(0)),
                e(Ty::U64, E::Local(1)),
            )],
        },
    ];
    let mut p = Program {
        functions: vec![f, caller],
    };
    for (start, len) in [(0, 64), (150, 64), (255, 1)] {
        assert_eq!(
            execute(&p, "run", &[Value::U64(start), Value::U64(len)], 3000),
            Outcome::Returned(Value::U8(42))
        );
    }
    for (start, len) in [(256, 1), (255, 2), (u64::MAX, 1), (1, u64::MAX)] {
        trapped(
            execute(&p, "run", &[Value::U64(start), Value::U64(len)], 3000),
            "exclusive slice borrow extent out of bounds",
        );
    }
    trapped(
        execute(&p, "run", &[Value::U64(0), Value::U64(65)], 3000),
        "exclusive slice length exceeds cap",
    );
    // A one-element view into a much larger valid backing cannot write its
    // second logical cell, nor any cell of an empty endpoint view.
    p.functions[0].blocks[0].statements[0] = slice_store(0, uint(1), e(Ty::U8, E::Int(42)));
    trapped(
        execute(&p, "run", &[Value::U64(20), Value::U64(1)], 3000),
        "exclusive slice index out of bounds",
    );
    trapped(
        execute(&p, "run", &[Value::U64(256), Value::U64(0)], 3000),
        "exclusive slice index out of bounds",
    );
    trapped(
        execute(
            &p,
            "set_first",
            &[Value::SharedSlice(vec![Value::U8(1), Value::U8(2)])],
            1000,
        ),
        "argument type mismatch",
    );
    trapped(
        execute(
            &p,
            "set_first",
            &[Value::ExclusiveSlice(vec![Value::I8(1)])],
            1000,
        ),
        "argument type mismatch",
    );
    trapped(
        execute(
            &p,
            "set_first",
            &[Value::ExclusiveSlice(vec![Value::U8(1); 65])],
            1000,
        ),
        "exclusive slice length exceeds cap",
    );
}
#[test]
fn disjoint_exclusive_slice_effects_and_shared_view_remain_exact() {
    let r = exclusive_slice_ty(Ty::Bool);
    let shared = shared_slice_ty(Ty::Bool);
    let a = Ty::Array(Box::new(Ty::Bool), 3);
    let mut f = fun(dynamic_at(&shared, E::Local(2), uint(0)));
    f.total = true;
    f.name = "both".into();
    f.locals = vec![
        immutable("left", r.clone()),
        immutable("right", r.clone()),
        immutable("observer", shared.clone()),
    ];
    f.params = vec![0, 1, 2];
    f.blocks[0].statements = vec![
        slice_store(0, uint(0), b(true)),
        slice_store(1, uint(0), b(false)),
    ];
    f.ensures = vec![
        op(
            Ty::Bool,
            BinOp::Eq,
            dynamic_at(&r, E::Local(0), uint(0)),
            b(true),
        ),
        op(
            Ty::Bool,
            BinOp::Eq,
            dynamic_at(&r, E::Local(1), uint(0)),
            b(false),
        ),
        op(
            Ty::Bool,
            BinOp::Eq,
            dynamic_at(&shared, E::Local(2), uint(0)),
            dynamic_at(&shared, E::Old(2), uint(0)),
        ),
    ];
    let out = Ty::Array(Box::new(Ty::Bool), 7);
    let fields = vec![
        array_at(a.clone(), 0, 0),
        array_at(a.clone(), 0, 1),
        array_at(a.clone(), 0, 2),
        array_at(a.clone(), 1, 0),
        array_at(a.clone(), 1, 1),
        array_at(a.clone(), 1, 2),
        e(Ty::Bool, E::Local(3)),
    ];
    let mut caller = fun(e(out, E::Array(fields)));
    caller.total = true;
    caller.locals = vec![
        local("a", a.clone()),
        local("b", a.clone()),
        local("observer", a.clone()),
        local("out", Ty::Bool),
    ];
    let arr = |args: [bool; 3]| e(a.clone(), E::Array(args.into_iter().map(b).collect()));
    caller.blocks[0].statements = vec![
        Statement::Assign {
            place: Place::Local(0),
            value: arr([false, false, true]),
        },
        Statement::Assign {
            place: Place::Local(1),
            value: arr([true, true, true]),
        },
        Statement::Assign {
            place: Place::Local(2),
            value: arr([true, false, false]),
        },
        Statement::Call {
            dest: 3,
            function: "both".into(),
            args: vec![
                slice_borrow(&r, 0, uint(1), uint(1)),
                slice_borrow(&r, 1, uint(2), uint(1)),
                slice_borrow(&shared, 2, uint(0), uint(1)),
            ],
        },
    ];
    let mut p = Program {
        functions: vec![f, caller],
    };
    assert_eq!(
        execute(&p, "run", &[], 3000),
        Outcome::Returned(Value::Array(
            [false, true, true, true, true, false, true]
                .into_iter()
                .map(Value::Bool)
                .collect()
        ))
    );
    // Conservative whole-owner exclusivity rejects even disjoint intervals.
    if let Statement::Call { args, .. } = &mut p.functions[1].blocks[0].statements[3] {
        args[1] = slice_borrow(&r, 0, uint(2), uint(1));
    }
    assert_trap_chain(&p, "exclusive reference call argument aliases");
    if let Statement::Call { args, .. } = &mut p.functions[1].blocks[0].statements[3] {
        args[1] = slice_borrow(&r, 1, uint(2), uint(1));
        args[2] = slice_borrow(&shared, 0, uint(0), uint(1));
    }
    p.functions[1].entry = 1;
    p.functions[1]
        .blocks
        .push(block(Terminator::Return(b(false))));
    assert_trap_chain(&p, "exclusive reference call argument aliases");
}
#[test]
fn malformed_exclusive_slice_modes_and_dead_store_shapes_fail_closed() {
    let r = exclusive_slice_ty(Ty::I64);
    let shared = shared_slice_ty(Ty::I64);
    let mut f = dynamic_writer(&r, int(42));
    f.blocks
        .push(block(Terminator::Return(e(Ty::Unit, E::Unit))));
    f.blocks[1].statements.push(slice_store(0, int(0), int(42)));
    trapped(
        execute(&Program { functions: vec![f] }, "set_first", &[], 1000),
        "exclusive reference store type mismatch",
    );
    let f = dynamic_writer(&shared, int(42));
    trapped(
        execute(&Program { functions: vec![f] }, "set_first", &[], 1000),
        "exclusive reference store type mismatch",
    );
    let a = Ty::Array(Box::new(Ty::I64), 2);
    let mut caller = fun(int(0));
    caller.locals = vec![immutable("owner", a.clone()), local("done", Ty::Unit)];
    caller.blocks[0].statements = vec![Statement::Call {
        dest: 1,
        function: "set_first".into(),
        args: vec![slice_borrow(&r, 0, uint(0), uint(1))],
    }];
    let mut p = Program {
        functions: vec![dynamic_writer(&r, int(42)), caller],
    };
    assert_trap_chain(&p, "exclusive slice borrow owner type mismatch");
    p.functions[1].locals[0].mutable = true;
    assert_trap_chain(&p, "uninitialized exclusive slice owner");
    let mut f = dynamic_writer(&r, int(42));
    f.ensures.push(op(
        Ty::Bool,
        BinOp::Eq,
        dynamic_len(&r, E::Local(0)),
        uint(0),
    ));
    trapped(
        execute(
            &Program { functions: vec![f] },
            "set_first",
            &[Value::ExclusiveSlice(vec![Value::I64(1)])],
            1000,
        ),
        "postcondition false",
    );
}

#[test]
fn forwarded_exclusive_slice_origin_cannot_be_duplicated_or_retyped() {
    let r = exclusive_slice_ty(Ty::I64);
    let mut two = dynamic_writer(&r, int(42));
    two.locals.push(immutable("second", r.clone()));
    two.params.push(1);
    let mut relay = fun(e(Ty::Unit, E::Unit));
    relay.name = "relay".into();
    relay.total = true;
    relay.locals = vec![immutable("r", r.clone()), local("done", Ty::Unit)];
    relay.params = vec![0];
    relay.blocks[0].statements = vec![Statement::Call {
        dest: 1,
        function: "set_first".into(),
        args: vec![e(r.clone(), E::Local(0)), e(r.clone(), E::Local(0))],
    }];
    let mut p = Program {
        functions: vec![two, relay],
    };
    let input = Value::ExclusiveSlice(vec![Value::I64(5)]);
    trapped(
        execute(&p, "relay", std::slice::from_ref(&input), 1000),
        "exclusive reference call argument aliases",
    );
    // A forged shared type around the same mutable origin cannot weaken
    // exclusivity or fabricate a new pointer identity.
    let shared = shared_slice_ty(Ty::I64);
    p.functions[0].locals[1].ty = shared.clone();
    if let Statement::Call { args, .. } = &mut p.functions[1].blocks[0].statements[0] {
        args[1] = e(shared, E::Local(0));
    }
    trapped(
        execute(&p, "relay", &[input], 1000),
        "invalid shared reference parameter",
    );
}
