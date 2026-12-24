use rable_logic::{Report, Verdict, certify_linear, verify};
use rable_mir::{BinOp, Expr, ExprKind, Local, Program, Statement, Terminator, Ty, lower};
fn mir(src: &str) -> Program {
    lower(&rable_syntax::parse(src).expect("parse fixture")).expect("lower fixture")
}
fn check(src: &str) -> Report {
    verify(&mir(src))
}
fn good(src: &str) {
    let r = check(src);
    assert!(r.verified.is_some(), "{src}\n{:?}", r.findings);
}
fn record(name: &str, fields: Vec<(&str, Ty)>) -> Ty {
    Ty::Record {
        name: name.into(),
        fields: fields.into_iter().map(|(n, t)| (n.into(), t)).collect(),
    }
}
fn local(id: usize, ty: Ty) -> Expr {
    Expr {
        ty,
        kind: ExprKind::Local(id),
    }
}
fn field(base: Expr, index: usize, ty: Ty) -> Expr {
    Expr {
        ty,
        kind: ExprKind::Field(Box::new(base), index),
    }
}
fn eq(a: Expr, b: Expr) -> Expr {
    Expr {
        ty: Ty::Bool,
        kind: ExprKind::Binary(BinOp::Eq, Box::new(a), Box::new(b)),
    }
}
const DEFS: &str = "struct Inner{x:i64,flag:bool} struct Outer{inner:Inner,count:u64}";

/// Construct nested nominal input and nested projection directly in typed
/// MIR without depending on phase24 source lowering.
fn direct_program() -> Program {
    let mut p = mir("struct Inner{x:i64,flag:bool} fn f(a:Inner)->i64{return a.x;}");
    let f = &mut p.functions[0];
    let id = f.params[0];
    let inner = f.locals[id].ty.clone();
    let outer = record("Outer", vec![("inner", inner.clone()), ("count", Ty::U64)]);
    f.locals[id].ty = outer.clone();
    f.blocks[0].statements.clear();
    f.blocks[0].terminator = Terminator::Return(field(
        field(local(id, outer.clone()), 0, inner.clone()),
        0,
        Ty::I64,
    ));
    f.ensures = vec![eq(
        Expr {
            ty: Ty::I64,
            kind: ExprKind::Result,
        },
        field(
            field(
                Expr {
                    ty: outer,
                    kind: ExprKind::Old(id),
                },
                0,
                inner,
            ),
            0,
            Ty::I64,
        ),
    )];
    p
}
#[test]
fn direct_mir_nested_old_projection_and_linear_certificate() {
    let p = direct_program();
    let r = verify(&p);
    assert!(r.verified.is_some(), "{:?}", r.findings);
    let cert = certify_linear(&p).expect("nested scalar projection linear");
    assert!(!cert.certificates().is_empty());
}
#[test]
fn conflicting_nested_nominal_child_always_rejected() {
    let mut p = direct_program();
    let wrong = record(
        "OtherParent",
        vec![(
            "child",
            record("Inner", vec![("x", Ty::Bool), ("flag", Ty::Bool)]),
        )],
    );
    p.functions[0].locals.push(Local {
        name: "unused".into(),
        ty: wrong,
        mutable: false,
    });
    let r = verify(&p);
    assert!(r.verified.is_none());
    assert!(
        r.findings
            .iter()
            .any(|f| f.obligation.contains("conflicting layouts")),
        "{:?}",
        r.findings
    );
}
#[test]
fn malformed_nested_projection_and_forced_record_equality_even_dead() {
    let p = direct_program();
    let id = p.functions[0].params[0];
    let outer = p.functions[0].locals[id].ty.clone();
    let Ty::Record { fields, .. } = &outer else {
        panic!("outer")
    };
    let inner = fields[0].1.clone();
    for predicate in [
        eq(
            field(
                field(local(id, outer.clone()), 0, inner.clone()),
                99,
                Ty::I64,
            ),
            Expr {
                ty: Ty::I64,
                kind: ExprKind::Int(0),
            },
        ),
        eq(
            field(
                field(local(id, outer.clone()), 0, inner.clone()),
                0,
                Ty::Bool,
            ),
            Expr {
                ty: Ty::Bool,
                kind: ExprKind::Bool(false),
            },
        ),
        eq(
            field(local(id, inner.clone()), 0, Ty::I64),
            Expr {
                ty: Ty::I64,
                kind: ExprKind::Int(0),
            },
        ),
        eq(local(id, outer.clone()), local(id, outer.clone())),
    ] {
        let mut bad = p.clone();
        let f = &mut bad.functions[0];
        let mut dead = f.blocks[0].clone();
        dead.statements.push(Statement::Check {
            id: 999,
            kind: rable_mir::CheckKind::Assertion,
            predicate,
            span: rable_mir::Span::default(),
        });
        f.blocks.push(dead);
        assert!(verify(&bad).verified.is_none());
    }
}
#[test]
fn depth_word_count_and_invalid_child_shapes_are_bounded() {
    let p = direct_program();
    let mut chain = record("D0", vec![("leaf", Ty::I64)]);
    for d in 1..8 {
        chain = record(&format!("D{d}"), vec![("child", chain)]);
    }
    let mut valid = p.clone();
    valid.functions[0].locals.push(Local {
        name: "depth8".into(),
        ty: chain.clone(),
        mutable: false,
    });
    assert!(verify(&valid).verified.is_some());
    let deep = record("D8", vec![("child", chain)]);
    let leaf = Ty::Record {
        name: "Leaf16".into(),
        fields: (0..16).map(|i| (format!("f{i}"), Ty::U8)).collect(),
    };
    let ok = record(
        "Words32",
        vec![("left", leaf.clone()), ("right", leaf.clone())],
    );
    let mut valid = p.clone();
    valid.functions[0].locals.push(Local {
        name: "words32".into(),
        ty: ok.clone(),
        mutable: false,
    });
    assert!(verify(&valid).verified.is_some());
    for invalid in [
        deep,
        record("Words33", vec![("child", ok), ("extra", Ty::Bool)]),
        record(
            "BadArray",
            vec![(
                "bad",
                Ty::Array(Box::new(Ty::Array(Box::new(Ty::I64), 1)), 1),
            )],
        ),
        record(
            "BadRef",
            vec![(
                "bad",
                Ty::Ref {
                    mutable: false,
                    inner: Box::new(Ty::Array(Box::new(Ty::I64), 1)),
                },
            )],
        ),
        record(
            "BadEnum",
            vec![(
                "bad",
                Ty::Enum {
                    name: "Flag".into(),
                    variants: vec!["A".into(), "B".into()],
                },
            )],
        ),
        record(
            "Cycle",
            vec![("child", record("Cycle", vec![("leaf", Ty::I64)]))],
        ),
    ] {
        let mut bad = p.clone();
        bad.functions[0].locals.push(Local {
            name: "unused".into(),
            ty: invalid,
            mutable: false,
        });
        assert!(verify(&bad).verified.is_none());
    }
}
#[test]
fn nested_hierarchical_copy_old_and_aggregate_return() {
    good(&format!(
        "{DEFS} #[total] fn copy(a:Outer)->Outer ensures{{result.inner.x==old(a).inner.x && result.inner.flag==old(a).inner.flag && result.count==old(a).count}}{{return a;}} fn f(a:Outer)->i64 ensures{{result==a.inner.x}}{{let mut p:Outer=copy(a);let q:Outer=p;p=new Outer{{count:1,inner:new Inner{{flag:false,x:42}}}};return q.inner.x;}}"
    ));
    good(
        "struct Box<T>{value:T} struct Outer{child:Box<u64>,ok:bool} #[total] fn make(x:u64)->Outer ensures{result.child.value==old(x) && result.ok}{return new Outer{ok:true,child:new Box<u64>{value:x}};} fn f(x:u64)->u64 ensures{result==x}{return make(x).child.value;}",
    );
}
#[test]
fn nested_characteristic_exact_counterexample_replayed_leaf_types() {
    let r = check(&format!(
        "{DEFS} fn f(p:Outer)->i64 requires{{p.inner.x==7 && p.inner.flag && p.count==9}} ensures{{result==8}}{{return p.inner.x;}}"
    ));
    let f = r
        .findings
        .iter()
        .find(|f| f.verdict == Verdict::Refuted)
        .unwrap_or_else(|| panic!("{:?}", r.findings));
    assert_eq!(
        f.counterexample,
        [
            ("p.inner.x".into(), "7".into()),
            ("p.inner.flag".into(), "true".into()),
            ("p.count".into(), "9".into())
        ]
    );
}
#[test]
fn nested_constructor_source_order_copy_survives_later_mutating_call() {
    good(
        "struct Inner{x:i64} struct Outer{later:i64,first:Inner} #[total] fn mutate(r:&mut [i64;1])->i64 ensures{(*r)[0]==42 && result==old(*r)[0]}{let x:i64=(*r)[0];(*r)[0]=42;return x;} fn f(a:[i64;1])->i64 ensures{result==a[0]}{let mut b:[i64;1]=a;let value:Outer=new Outer{first:new Inner{x:b[0]},later:mutate(&mut b)};assert(value.later==a[0]);assert(b[0]==42);return value.first.x;}",
    );
}
#[test]
fn record_abi_counts_flattened_leaves_not_immediate_children() {
    let fields = (0..16)
        .map(|i| format!("f{i}:u8"))
        .collect::<Vec<_>>()
        .join(",");
    let s = format!(
        "struct Leaf{{{fields}}} struct Root{{left:Leaf,right:Leaf}} #[total] fn h(a:Root)->u8 ensures{{result==a.left.f0}}{{return a.left.f0;}} fn f(a:Root)->u8 ensures{{result==a.left.f0}}{{return h(a);}}"
    );
    good(&s);
    let mut p = mir(&s);
    let callee = p.functions.iter_mut().find(|f| f.name == "h").unwrap();
    callee.params.push(callee.locals.len());
    callee.locals.push(Local {
        name: "extra".into(),
        ty: Ty::Bool,
        mutable: false,
    });
    let caller = p.functions.iter_mut().find(|f| f.name == "f").unwrap();
    for block in &mut caller.blocks {
        for stmt in &mut block.statements {
            if let Statement::Call { args, .. } = stmt {
                args.push(Expr {
                    ty: Ty::Bool,
                    kind: ExprKind::Bool(true),
                });
            }
        }
    }
    let r = verify(&p);
    assert!(r.verified.is_none());
    assert!(
        r.findings
            .iter()
            .any(|f| f.obligation.contains("ABI words")),
        "{:?}",
        r.findings
    );
}

#[test]
fn nested_record_loop_havoc_remains_a_deep_owned_value() {
    good(
        "struct Counter{n:u8} struct State{child:Counter,done:bool} #[total] fn f(n:u8)->u8 ensures{result==0}{let mut s:State=new State{child:new Counter{n:n},done:false};while s.child.n>0 invariant{s.child.n>=0} decreases{s.child.n}{s=new State{child:new Counter{n:s.child.n-1},done:s.child.n==1};}return s.child.n;}",
    );
}

#[test]
fn nested_aggregate_result_hidden_pointer_consumes_an_abi_word() {
    let fields = (0..16)
        .map(|i| format!("f{i}:u8"))
        .collect::<Vec<_>>()
        .join(",");
    let src = format!(
        "struct Leaf{{{fields}}} struct Root{{left:Leaf,right:Leaf}} #[total] fn h(a:Root)->u8{{return a.left.f0;}}"
    );
    let mut p = mir(&src);
    let f = &mut p.functions[0];
    let id = f.params[0];
    f.ret = f.locals[id].ty.clone();
    f.blocks[0].statements.clear();
    f.blocks[0].terminator = Terminator::Return(local(id, f.ret.clone()));
    let r = verify(&p);
    assert!(r.verified.is_none());
    assert!(
        r.findings
            .iter()
            .any(|f| f.obligation.contains("ABI words")),
        "{:?}",
        r.findings
    );
}
