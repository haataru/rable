use rable_logic::{Report, Verdict, certify_linear, verify};
use rable_mir::{BinOp, Expr, ExprKind, Program, Statement, Terminator, Ty, lower};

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
const MAYBE: &str = "enum Maybe { None, Some(i64) }";
const REPLY: &str = "enum Reply { Fail(u8), Ok(i64,bool), Empty }";
fn maybe(src: &str) -> String {
    format!("{MAYBE}\n{src}")
}
fn reply(src: &str) -> String {
    format!("{REPLY}\n{src}")
}

#[test]
fn fresh_sum_domain_and_inactive_defaults_prove_canonical_equality() {
    let p = mir(&maybe(
        "fn f(m:Maybe)->bool requires{is_variant(m,Maybe::None)} ensures{result}{return m==Maybe::None;}",
    ));
    let (r, tr) = rable_logic::verify_with_trace(&p);
    assert!(r.verified.is_some(), "{:?}", r.findings);
    assert!(
        tr.iter()
            .any(|q| q.smtlib.contains("(or (= v0 1) (= v1 0))"))
    );
    certify_linear(&p).expect("linear certificate");
    good(&reply(
        "fn f(r:Reply)->bool requires{is_variant(r,Reply::Empty)} ensures{result}{return r==Reply::Empty;}",
    ));
}
#[test]
fn active_payload_equality_and_name_preservation() {
    good(&reply(
        "fn f(r:Reply)->bool requires{is_variant(r,Reply::Ok) && payload(r,Reply::Ok,0)==7 && payload(r,Reply::Ok,1)} ensures{result}{return r==Reply::Ok(7,true);}",
    ));
    good(&reply(
        "fn f(r:Reply)->bool requires{is_variant(r,Reply::Fail) && payload(r,Reply::Fail,0)==3} ensures{result}{return r!=Reply::Fail(4);}",
    ));
}
#[test]
fn exhaustive_match_binds_only_active_payload() {
    let p = mir(&maybe(
        "fn f(m:Maybe)->i64 ensures{(is_variant(m,Maybe::None) && result==0) || (is_variant(m,Maybe::Some) && result==payload(m,Maybe::Some,0))}{match m{Maybe::None=>{return 0;},Maybe::Some(x)=>{return x;}}}",
    ));
    let r = verify(&p);
    assert!(r.verified.is_some(), "{:?}", r.findings);
    // Guarded contract definedness contains implication, outside the
    // current independent linear parser. Ordinary verification still proves
    // it; a simpler match with a linear range invariant is certifiable.
    assert!(matches!(
        certify_linear(&p),
        Err(rable_logic::linear::LinearError::Unsupported(_))
    ));
    let p = mir(&maybe(
        "fn f(m:Maybe)->i64 ensures{result>=0}{match m{Maybe::None=>{return 0;},Maybe::Some(x)=>{if x>=0{return x;}else{return 0;}}}}",
    ));
    certify_linear(&p).expect("linear match certificate");
}
#[test]
fn sum_return_call_contract_and_independent_copy() {
    good(&reply(
        "#[total] fn make(x:i64)->Reply ensures{is_variant(result,Reply::Ok) && payload(result,Reply::Ok,0)==old(x) && payload(result,Reply::Ok,1)}{return Reply::Ok(x,true);} fn f(x:i64)->i64 ensures{result==x}{let mut a:Reply=make(x);let b:Reply=a;a=make(9);return payload(b,Reply::Ok,0);}",
    ));
    good(&maybe(
        "#[total] fn copy(m:Maybe)->Maybe ensures{result==old(m)} {return m;} fn f(m:Maybe)->bool ensures{result}{return copy(m)==m;}",
    ));
}
#[test]
fn payload_is_partial_in_runtime_and_contracts() {
    for src in [
        maybe(
            "fn f(m:Maybe)->i64 requires{is_variant(m,Maybe::None)}{return payload(m,Maybe::Some,0);}",
        ),
        maybe(
            "fn f(m:Maybe)->i64 requires{is_variant(m,Maybe::None)} ensures{payload(m,Maybe::Some,0)==0}{return 0;}",
        ),
    ] {
        let r = check(&src);
        assert!(r.verified.is_none());
        let f = r
            .findings
            .iter()
            .find(|f| f.verdict == Verdict::Refuted)
            .unwrap_or_else(|| panic!("{src}\n{:?}", r.findings));
        assert_eq!(f.counterexample, [("m".into(), "None".into())]);
        assert!(f.obligation.contains("definedness"));
    }
    good(&maybe(
        "fn f(m:Maybe)->i64 ensures{!is_variant(m,Maybe::Some) || payload(m,Maybe::Some,0)==payload(m,Maybe::Some,0)}{return 0;}",
    ));
}
#[test]
fn confirmed_witness_displays_only_active_typed_payload() {
    let r = check(&reply(
        "fn f(r:Reply)->i64 requires{is_variant(r,Reply::Ok) && payload(r,Reply::Ok,0)==(-3) && payload(r,Reply::Ok,1)} ensures{result==9}{return payload(r,Reply::Ok,0);}",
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
            ("r".into(), "Ok".into()),
            ("r.Ok.0".into(), "-3".into()),
            ("r.Ok.1".into(), "true".into())
        ]
    );
    assert!(f.counterexample.iter().all(|(k, _)| !k.contains("Fail")));
}
#[test]
fn sum_caller_precondition_false_has_named_active_witness() {
    let r = check(&maybe(
        "#[total] fn get(m:Maybe)->i64 requires{is_variant(m,Maybe::Some) && payload(m,Maybe::Some,0)>0} ensures{result==payload(m,Maybe::Some,0)}{return payload(m,Maybe::Some,0);} fn f(m:Maybe)->i64 requires{m==Maybe::Some(-1)}{return get(m);}",
    ));
    assert!(r.verified.is_none());
    let f = r
        .findings
        .iter()
        .find(|f| f.function == "f" && f.verdict == Verdict::Refuted)
        .unwrap_or_else(|| panic!("{:?}", r.findings));
    assert_eq!(
        f.counterexample,
        [
            ("m".into(), "Some".into()),
            ("m.Some.0".into(), "-1".into())
        ]
    );
}
#[test]
fn weak_sum_return_contract_cannot_invent_active_variant() {
    let r = check(&maybe(
        "#[total] fn copy(m:Maybe)->Maybe{return m;} fn f(m:Maybe)->bool requires{is_variant(m,Maybe::Some)} ensures{result}{return is_variant(copy(m),Maybe::Some);}",
    ));
    assert!(r.verified.is_none());
    assert!(
        r.findings
            .iter()
            .any(|f| f.function == "f" && f.verdict == Verdict::Unknown)
    );
    assert!(r.findings.iter().all(|f| f.counterexample.is_empty()));
}
#[test]
fn malformed_sum_constructor_tag_and_field_index_rejected_even_dead() {
    let p = mir(&maybe("fn f(m:Maybe)->i64{return 0;}"));
    let mut bad = p.clone();
    let f = &mut bad.functions[0];
    let id = f.params[0];
    let ty = f.locals[id].ty.clone();
    let mut dead = f.blocks[0].clone();
    dead.terminator = Terminator::Return(Expr {
        ty: Ty::I64,
        kind: ExprKind::SumField {
            base: Box::new(Expr {
                ty: ty.clone(),
                kind: ExprKind::Local(id),
            }),
            variant: 1,
            field: usize::MAX,
        },
    });
    f.blocks.push(dead);
    assert!(verify(&bad).verified.is_none());
    let mut bad = p;
    let f = &mut bad.functions[0];
    let dst = f.locals.len();
    f.locals.push(rable_mir::Local {
        name: "bad".into(),
        ty: ty.clone(),
        mutable: false,
    });
    let mut dead = f.blocks[0].clone();
    dead.statements.push(Statement::Assign {
        place: rable_mir::Place::Local(dst),
        value: Expr {
            ty,
            kind: ExprKind::SumVariant {
                variant: 99,
                fields: vec![],
            },
        },
    });
    f.blocks.push(dead);
    assert!(verify(&bad).verified.is_none());
}
#[test]
fn wrong_sum_nominal_equality_and_cross_kind_layout_rejected() {
    let p = mir("enum A{X(i64)} enum B{X(i64)} fn f(a:A,b:B)->bool{return a==A::X(1);}");
    let mut bad = p.clone();
    let f = &mut bad.functions[0];
    let a = f.params[0];
    let b = f.params[1];
    let at = f.locals[a].ty.clone();
    let bt = f.locals[b].ty.clone();
    f.blocks[0].terminator = Terminator::Return(Expr {
        ty: Ty::Bool,
        kind: ExprKind::Binary(
            BinOp::Eq,
            Box::new(Expr {
                ty: at,
                kind: ExprKind::Local(a),
            }),
            Box::new(Expr {
                ty: bt,
                kind: ExprKind::Local(b),
            }),
        ),
    });
    assert!(verify(&bad).verified.is_none());
    let mut bad = p;
    bad.functions[0].locals.push(rable_mir::Local {
        name: "collision".into(),
        ty: Ty::Enum {
            name: "A".into(),
            variants: vec!["X".into()],
        },
        mutable: false,
    });
    assert!(verify(&bad).verified.is_none());
}

#[test]
fn flat_sum_words_plus_hidden_result_slot_respect_cap() {
    let payload = (0..15).map(|_| "i8").collect::<Vec<_>>().join(",");
    let src = format!(
        "enum Wide {{ Empty, V({payload}) }} #[total] fn copy(w:Wide,a:[i8;15])->Wide ensures{{result==w}}{{return w;}}"
    );
    let mut p = mir(&src);
    let r = verify(&p);
    assert!(r.verified.is_some(), "{:?}", r.findings);
    let f = &mut p.functions[0];
    f.params.push(f.locals.len());
    f.locals.push(rable_mir::Local {
        name: "extra".into(),
        ty: Ty::Bool,
        mutable: false,
    });
    let r = verify(&p);
    assert!(r.verified.is_none());
    assert!(r.findings[0].obligation.contains("<=32 ABI words"));
}
#[test]
fn sum_layouts_reject_nested_or_empty_payload_and_oversized_storage() {
    let p = mir(&maybe("fn f()->i64{return 0;}"));
    for ty in [
        Ty::Sum {
            name: "Bad".into(),
            variants: vec![("V".into(), vec![])],
        },
        Ty::Sum {
            name: "Bad".into(),
            variants: vec![("V".into(), vec![Ty::U8; 16])],
        },
        Ty::Sum {
            name: "Bad".into(),
            variants: vec![("V".into(), vec![Ty::U8]), ("V".into(), vec![])],
        },
        Ty::Sum {
            name: "Bad".into(),
            variants: vec![("V".into(), vec![Ty::Array(Box::new(Ty::I8), 32)])],
        },
        Ty::Array(
            Box::new(Ty::Sum {
                name: "Bad".into(),
                variants: vec![("V".into(), vec![Ty::I8])],
            }),
            1,
        ),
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
fn sum_loop_havoc_retains_inactive_slot_constraints() {
    good(&maybe(
        "#[total] fn f(n:u8)->bool ensures{result}{let mut count:u8=n;let mut v:Maybe=Maybe::None;while count>0 invariant{is_variant(v,Maybe::None)} decreases{count}{v=Maybe::None;count=count-1;}return v==Maybe::None;}",
    ));
}
#[test]
fn sum_result_constructor_contract_uses_mathematical_intermediate() {
    good(
        "enum Wide { X(i8) } fn f(x:i8)->i16 requires{x==127} ensures{result==cast::<i16>(payload(Wide::X(x+1),Wide::X,0))}{return 128;}",
    );
}
