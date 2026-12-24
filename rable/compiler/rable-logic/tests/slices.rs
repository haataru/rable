use rable_logic::{Report, Verdict, certify_linear, verify};
use rable_mir::{BinOp, Expr, ExprKind, Program, Terminator, Ty, lower};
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
fn lit(t: Ty, n: i128) -> Expr {
    Expr {
        ty: t,
        kind: ExprKind::Int(n),
    }
}
fn u(n: i128) -> Expr {
    lit(Ty::U64, n)
}
fn local(p: &Program, i: usize) -> Expr {
    let f = &p.functions[0];
    let id = f.params[i];
    Expr {
        ty: f.locals[id].ty.clone(),
        kind: ExprKind::Local(id),
    }
}
fn binary(op: BinOp, a: Expr, b: Expr, t: Ty) -> Expr {
    Expr {
        ty: t,
        kind: ExprKind::Binary(op, Box::new(a), Box::new(b)),
    }
}
fn slice(base: Expr, start: Expr, len: Expr, index: Expr, ty: Ty) -> Expr {
    Expr {
        ty,
        kind: ExprKind::SliceIndex {
            base: Box::new(base),
            start: Box::new(start),
            len: Box::new(len),
            index: Box::new(index),
        },
    }
}
fn reflexive_contract(p: &mut Program, e: Expr) {
    p.functions[0]
        .ensures
        .push(binary(BinOp::Eq, e.clone(), e, Ty::Bool));
}

#[test]
fn logical_slice_projection_equals_the_exact_backing_element() {
    let mut p = mir(
        "fn f(a:[i64;4],start:u64,n:u64,i:u64)->i64 requires{start+n<=4} requires{i<n}{return 0;}",
    );
    let (a, s, n, i) = (local(&p, 0), local(&p, 1), local(&p, 2), local(&p, 3));
    let view = slice(a.clone(), s.clone(), n, i.clone(), Ty::I64);
    let at = binary(BinOp::Add, s, i, Ty::U64);
    let backing = Expr {
        ty: Ty::I64,
        kind: ExprKind::Index(Box::new(a), Box::new(at)),
    };
    p.functions[0]
        .ensures
        .push(binary(BinOp::Eq, view, backing, Ty::Bool));
    let r = verify(&p);
    assert!(r.verified.is_some(), "{:?}", r.findings);
}
#[test]
fn backing_in_bounds_does_not_make_out_of_slice_index_defined() {
    let mut p = mir(
        "fn f(a:[i64;4],start:u64,n:u64,i:u64)->i64 requires{start==1 && n==1 && i==1}{return 0;}",
    );
    let e = slice(
        local(&p, 0),
        local(&p, 1),
        local(&p, 2),
        local(&p, 3),
        Ty::I64,
    );
    reflexive_contract(&mut p, e);
    let r = verify(&p);
    assert!(r.verified.is_none());
    let f = r
        .findings
        .iter()
        .find(|f| f.verdict == Verdict::Refuted)
        .unwrap_or_else(|| panic!("{:?}", r.findings));
    assert!(f.obligation.contains("definedness"));
    assert!(f.counterexample.contains(&("start".into(), "1".into())));
    assert!(f.counterexample.contains(&("n".into(), "1".into())));
    assert!(f.counterexample.contains(&("i".into(), "1".into())));
}
#[test]
fn all_mathematical_slice_coordinates_and_interval_are_checked() {
    let negative = binary(BinOp::Sub, u(0), u(1), Ty::U64);
    for (s, n, i) in [
        (negative.clone(), u(3), u(1)), // negative start, physical index 0
        (u(0), negative.clone(), u(0)), // negative length
        (u(1), u(1), negative),         // negative index, physical index 0
        (u(3), u(2), u(0)),             // invalid interval, chosen element legal
        (u(4), u(0), u(0)),             // empty slice at endpoint
    ] {
        let mut p = mir("fn f(a:[i64;4])->i64{return 0;}");
        let e = slice(local(&p, 0), s, n, i, Ty::I64);
        reflexive_contract(&mut p, e);
        let r = verify(&p);
        assert!(r.verified.is_none());
        assert!(
            r.findings
                .iter()
                .any(|f| f.verdict == Verdict::Refuted && f.obligation.contains("definedness")),
            "{:?}",
            r.findings
        );
    }
}
#[test]
fn short_circuit_can_guard_partial_logical_slice_selection() {
    let mut p = mir("fn f(a:[i64;2],i:u64)->i64{return 0;}");
    let v = slice(local(&p, 0), u(0), u(1), local(&p, 1), Ty::I64);
    let cond = binary(BinOp::Ge, local(&p, 1), u(1), Ty::Bool);
    let eq = binary(BinOp::Eq, v.clone(), v, Ty::Bool);
    p.functions[0]
        .ensures
        .push(binary(BinOp::Or, cond, eq, Ty::Bool));
    let r = verify(&p);
    assert!(r.verified.is_some(), "{:?}", r.findings);
}
#[test]
fn slice_logical_expression_cannot_escape_into_runtime_even_if_dead() {
    let mut p = mir("fn f(a:[i64;4])->i64{return 0;}");
    let e = slice(local(&p, 0), u(0), u(1), u(0), Ty::I64);
    let mut block = p.functions[0].blocks[0].clone();
    block.terminator = Terminator::Return(e);
    p.functions[0].blocks.push(block);
    let r = verify(&p);
    assert!(r.verified.is_none());
    assert!(r.findings[0].obligation.contains("specification-only"));
}
#[test]
fn malformed_slice_types_rejected_even_in_logically_dead_contract() {
    let p = mir("fn f(a:[i64;4])->i64{return 0;}");
    for e in [
        slice(local(&p, 0), lit(Ty::I64, 0), u(1), u(0), Ty::I64),
        slice(local(&p, 0), u(0), lit(Ty::I8, 1), u(0), Ty::I64),
        slice(local(&p, 0), u(0), u(1), u(0), Ty::Bool),
        slice(u(0), u(0), u(1), u(0), Ty::I64),
    ] {
        let mut bad = p.clone();
        let eq = binary(BinOp::Eq, e.clone(), e, Ty::Bool);
        bad.functions[0].ensures.push(binary(
            BinOp::Or,
            Expr {
                ty: Ty::Bool,
                kind: ExprKind::Bool(true),
            },
            eq,
            Ty::Bool,
        ));
        let r = verify(&bad);
        assert!(r.verified.is_none());
        assert!(r.findings[0].obligation.contains("slice logical index"));
    }
}
#[test]
fn source_runtime_slice_index_has_distinct_dynamic_bound() {
    let r = check("fn f(a:[i64;4],i:u64)->i64 requires{i==1}{let s:&[i64]=&a[1..2];return s[i];}");
    assert!(r.verified.is_none());
    let f = r
        .findings
        .iter()
        .find(|f| f.verdict == Verdict::Refuted)
        .unwrap_or_else(|| panic!("{:?}", r.findings));
    assert!(f.counterexample.contains(&("i".into(), "1".into())));
}
#[test]
fn source_slice_loop_invariant_uses_guarded_relative_index() {
    good(
        "#[total] fn f(a:[i64;4])->i64 ensures{result==a[2]}{let s:&[i64]=&a[1..3];let mut i:u64=0;let mut x:i64=0;while i<s.len() invariant{i<=s.len()} invariant{i==0 || x==s[i-1]} decreases{s.len()-i}{x=s[i];i=i+1;}return x;}",
    );
}
#[test]
fn slice_length_and_interval_linear_proofs_are_certifiable() {
    let p = mir(
        "fn f(a:[i64;4],start:u64)->u64 requires{start<=4} ensures{result==4-start}{let s:&[i64]=&a[start..4];return s.len();}",
    );
    let c = certify_linear(&p).expect("linear interval/length proof");
    assert!(!c.certificates().is_empty());
}
