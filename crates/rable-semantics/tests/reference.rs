use rable_mir::{
    BasicBlock, BinOp, CheckKind, Expr, ExprKind as E, Function, Local, Place, Program, Span,
    Statement, Terminator, Ty,
};
use rable_semantics::{Outcome, Value, execute};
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
}
