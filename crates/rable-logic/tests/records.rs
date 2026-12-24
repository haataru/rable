use rable_logic::{Report, Verdict, certify_linear, verify};
use rable_mir::{Expr, ExprKind, Program, Statement, Terminator, Ty, lower};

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
const DEFINITIONS: &str = "struct Packet { n:u16, signed:i8, ok:bool }";
fn source(s: &str) -> String {
    format!("{DEFINITIONS}\n{s}")
}

#[test]
fn symbolic_heterogeneous_record_fields_and_exact_witness() {
    good(&source(
        "fn f(p:Packet)->u16 requires{p.n<100} ensures{result==p.n+1} {return p.n+1;}",
    ));
    let r = check(&source(
        "fn f(p:Packet)->u16 requires{p.signed==(-1) && p.ok} {return p.n+1;}",
    ));
    assert!(r.verified.is_none());
    let f = r
        .findings
        .iter()
        .find(|f| f.verdict == Verdict::Refuted)
        .unwrap_or_else(|| panic!("{:?}", r.findings));
    assert_eq!(
        f.counterexample,
        [
            ("p.n".into(), "65535".into()),
            ("p.signed".into(), "-1".into()),
            ("p.ok".into(), "true".into())
        ]
    );
}
#[test]
fn source_order_constructor_and_value_copy_snapshot() {
    good(&source(
        "fn f(p:Packet)->i8 ensures{result==old(p).signed} {let mut copy:Packet=p;let q:Packet=copy;copy=new Packet{ok:false,signed:42,n:1};return q.signed;}",
    ));
    good(&source(
        "fn f()->i8 ensures{result==(-17)}{let p:Packet=new Packet{ok:true,n:9,signed:-17};return p.signed;}",
    ));
}
#[test]
fn record_immutable_helper_inputs_substitute_all_nominal_fields() {
    good(&source(
        "fn f(p:Packet)->i16 requires{p.ok} ensures{result==cast::<i16>(p.signed)} {return get(p,1);} #[total] fn get(p:Packet,x:i16)->i16 requires{p.ok && x==1} ensures{result==cast::<i16>(old(p).signed)} {return cast::<i16>(p.signed);}",
    ));
    let r = check(&source(
        "fn f(p:Packet)->i8 requires{p.signed==7 && p.n==13} {return guarded(p);} #[total] fn guarded(p:Packet)->i8 requires{p.ok} ensures{result==p.signed} {return p.signed;}",
    ));
    assert!(r.verified.is_none());
    let f = r
        .findings
        .iter()
        .find(|f| f.verdict == Verdict::Refuted && f.function == "f")
        .unwrap_or_else(|| panic!("{:?}", r.findings));
    assert_eq!(
        f.counterexample,
        [
            ("p.n".into(), "13".into()),
            ("p.signed".into(), "7".into()),
            ("p.ok".into(), "false".into())
        ]
    );
}
#[test]
fn mathematical_field_arithmetic_yields_independent_linear_certificate() {
    let p = mir(&source(
        "fn f(p:Packet)->u16 requires{p.n<100} ensures{result==p.n+1} {return p.n+1;}",
    ));
    let certified = certify_linear(&p).expect("scalar field terms have linear certificates");
    assert!(!certified.certificates().is_empty());
}
#[test]
fn record_loop_havoc_models_whole_value_reassignment() {
    good(
        "struct Count {x:u8, done:bool} #[total] fn f(n:u8)->u8 ensures{result==0}{let mut p:Count=new Count{x:n,done:false};while p.x>0 invariant{p.x>=0} decreases{p.x}{p=new Count{x:p.x-1,done:p.x==1};} return p.x;}",
    );
}
#[test]
fn malformed_nominal_shape_and_projection_fail_closed_even_in_dead_mir() {
    let p = mir(&source("fn f(p:Packet)->u16 {return p.n;}"));
    // A forged projection outside the declaration's layout cannot pass.
    let mut invalid = p.clone();
    let f = &mut invalid.functions[0];
    f.blocks[0].terminator = Terminator::Return(Expr {
        ty: Ty::U16,
        kind: ExprKind::Field(
            Box::new(Expr {
                ty: f.locals[f.params[0]].ty.clone(),
                kind: ExprKind::Local(f.params[0]),
            }),
            99,
        ),
    });
    assert!(verify(&invalid).verified.is_none());
    // Change the expression's record layout without changing the saved nominal name.
    let mut invalid = p.clone();
    let f = &mut invalid.functions[0];
    let wrong = Ty::Record {
        name: "Packet".into(),
        fields: vec![("n".into(), Ty::U16)],
    };
    f.locals.push(rable_mir::Local {
        name: "bad".into(),
        ty: wrong,
        mutable: false,
    });
    assert!(verify(&invalid).verified.is_none());
    // Conflicting field names and record nesting are rejected, even when unused.
    for ty in [
        Ty::Record {
            name: "Invalid".into(),
            fields: vec![("x".into(), Ty::U8), ("x".into(), Ty::U8)],
        },
        Ty::Array(
            Box::new(Ty::Record {
                name: "Other".into(),
                fields: vec![("x".into(), Ty::U8)],
            }),
            33,
        ),
        Ty::Record {
            name: "NoFields".into(),
            fields: vec![],
        },
        Ty::Record {
            name: "Nested".into(),
            fields: vec![(
                "x".into(),
                Ty::Array(Box::new(Ty::Array(Box::new(Ty::U8), 1)), 1),
            )],
        },
    ] {
        let mut bad = p.clone();
        bad.functions[0].locals.push(rable_mir::Local {
            name: "bad".into(),
            ty,
            mutable: false,
        });
        assert!(verify(&bad).verified.is_none());
    }
}
#[test]
fn identical_structural_layout_cannot_cross_nominal_call_boundary() {
    let mut p = mir(
        "struct A{x:i8} struct B{x:i8} fn caller(a:A,b:B)->i8{return helper(a);} #[total] fn helper(a:A)->i8 ensures{result==a.x}{return a.x;}",
    );
    let f = &mut p.functions[0];
    let p_b = f.params[1];
    let b_ty = f.locals[p_b].ty.clone();
    let mut modified = false;
    for block in &mut f.blocks {
        for stmt in &mut block.statements {
            if let Statement::Call { args, .. } = stmt {
                args[0] = Expr {
                    ty: b_ty.clone(),
                    kind: ExprKind::Local(p_b),
                };
                modified = true;
            }
        }
    }
    assert!(modified);
    assert!(verify(&p).verified.is_none());
}

#[test]
fn record_abi_counts_heterogeneous_fields_toward_flat_word_limit() {
    let fields = (0..16)
        .map(|i| format!("f{i}:i8"))
        .collect::<Vec<_>>()
        .join(",");
    let src = format!(
        "struct Large {{{fields}}} fn f(a:Large,b:Large)->i8{{return h(a,b);}} #[total] fn h(a:Large,b:Large)->i8 ensures{{result==a.f0}}{{return a.f0;}}"
    );
    let mut p = mir(&src);
    let r = verify(&p);
    assert!(r.verified.is_some(), "{:?}", r.findings);
    let helper = &mut p.functions[1];
    helper.params.push(helper.locals.len());
    helper.locals.push(rable_mir::Local {
        name: "extra".into(),
        ty: Ty::Bool,
        mutable: false,
    });
    for block in &mut p.functions[0].blocks {
        for s in &mut block.statements {
            if let Statement::Call { args, .. } = s {
                args.push(Expr {
                    ty: Ty::Bool,
                    kind: ExprKind::Bool(true),
                });
            }
        }
    }
    let r = verify(&p);
    assert!(r.verified.is_none());
    assert!(r.findings[0].obligation.contains("<=32 ABI words"));
}
#[test]
fn malformed_constructor_shape_and_record_parameter_write_rejected() {
    let mut p = mir(&source("fn f(p:Packet)->u16{ return p.n; }"));
    let f = &mut p.functions[0];
    let id = f.params[0];
    let record = f.locals[id].ty.clone();
    f.blocks[0].statements.push(Statement::Assign {
        place: rable_mir::Place::Local(id),
        value: Expr {
            ty: record.clone(),
            kind: ExprKind::Local(id),
        },
    });
    assert!(verify(&p).verified.is_none());
    let f = &mut p.functions[0];
    f.blocks[0].statements.clear();
    let dst = f.locals.len();
    f.locals.push(rable_mir::Local {
        name: "bad".into(),
        ty: record.clone(),
        mutable: false,
    });
    // A mathematically unreachable constructor cannot introduce a malformed
    // layout or missing field list into a nominally-admitted MIR.
    let mut block = f.blocks[0].clone();
    block.statements.push(Statement::Assign {
        place: rable_mir::Place::Local(dst),
        value: Expr {
            ty: record,
            kind: ExprKind::Record(vec![]),
        },
    });
    f.blocks.push(block);
    assert!(verify(&p).verified.is_none());
}
