use rable_logic::{Report, Verdict, verify};
use rable_mir::{Program, Statement, lower};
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
fn refute(src: &str, expected: &str) {
    let r = check(src);
    assert!(r.verified.is_none(), "{src}");
    let finding = r
        .findings
        .iter()
        .find(|f| f.verdict == Verdict::Refuted)
        .unwrap_or_else(|| panic!("{src}\n{:?}", r.findings));
    assert_eq!(
        finding.counterexample,
        vec![("x".into(), expected.into())],
        "{src}\n{:?}",
        r.findings
    );
}
const SIGNED: [(&str, i128, i128); 4] = [
    ("i8", i8::MIN as i128, i8::MAX as i128),
    ("i16", i16::MIN as i128, i16::MAX as i128),
    ("i32", i32::MIN as i128, i32::MAX as i128),
    ("i64", i64::MIN as i128, i64::MAX as i128),
];
const UNSIGNED: [(&str, i128); 4] = [
    ("u8", u8::MAX as i128),
    ("u16", u16::MAX as i128),
    ("u32", u32::MAX as i128),
    ("u64", u64::MAX as i128),
];
#[test]
fn signed_over_and_underflow_witnesses_are_exact_at_every_width() {
    for (ty, lo, hi) in SIGNED {
        refute(
            &format!("fn f(x:{ty})->{ty} {{return x+1;}}"),
            &hi.to_string(),
        );
        refute(
            &format!("fn f(x:{ty})->{ty} {{return x-1;}}"),
            &lo.to_string(),
        );
        refute(
            &format!("fn f(x:{ty})->{ty} {{return -x;}}"),
            &lo.to_string(),
        );
        good(&format!(
            "fn f(x:{ty})->{ty} requires{{x<{hi}}} ensures{{result>x}} {{return x+1;}}"
        ));
        good(&format!(
            "fn f(x:{ty})->{ty} requires{{x>{lo}}} ensures{{result<x}} {{return x-1;}}"
        ));
    }
}
#[test]
fn unsigned_over_and_underflow_witnesses_are_exact_at_every_width() {
    for (ty, hi) in UNSIGNED {
        refute(
            &format!("fn f(x:{ty})->{ty} {{return x+1;}}"),
            &hi.to_string(),
        );
        refute(&format!("fn f(x:{ty})->{ty} {{return x-1;}}"), "0");
        good(&format!(
            "fn f(x:{ty})->{ty} requires{{x<{hi}}} ensures{{result>x}} {{return x+1;}}"
        ));
        good(&format!(
            "fn f(x:{ty})->{ty} requires{{x>0}} ensures{{result<x}} {{return x-1;}}"
        ));
    }
}
#[test]
fn division_remainder_min_minus_one_checked_for_each_signed_width() {
    for (ty, lo, _) in SIGNED {
        for op in ["/", "%"] {
            let src = format!("fn f(x:{ty})->{ty} {{return x{op}(-1);}}");
            refute(&src, &lo.to_string());
            let mut p = mir(&src);
            // Public MIR does not need to be well-formed by construction:
            // dropping explicit checks must not make implicit arithmetic safe.
            for b in &mut p.functions[0].blocks {
                b.statements
                    .retain(|s| !matches!(s, Statement::Check { .. }));
            }
            let r = verify(&p);
            assert!(r.verified.is_none(), "{src}");
            assert!(
                r.findings.iter().any(|f| f.verdict == Verdict::Refuted
                    && f.counterexample == [("x".into(), lo.to_string())]),
                "{src}\n{:?}",
                r.findings
            );
        }
        good(&format!(
            "fn f()->{ty} ensures{{result==(-2)}}{{return (-7)/3;}}"
        ));
        good(&format!(
            "fn f()->{ty} ensures{{result==(-1)}}{{return (-7)%3;}}"
        ));
    }
}
#[test]
fn quantifier_arithmetic_remains_mathematical_with_narrow_types() {
    good("fn f()->i8 ensures{forall k:i8 in (127+1)..(127+2) {k>127}} {return 1;}");
    good("fn f()->u8 ensures{exists k:u8 in 255..(255+2) {k>255}} {return 1;}");
}
#[test]
fn narrow_arrays_and_calls_preserve_typed_elements() {
    good(
        "fn caller(a:[i8;2],i:i64)->i8 requires{0<=i && i<2} ensures{result==a[i]} {return safe_at(a,i);} #[total] fn safe_at(a:[i8;2],i:i64)->i8 requires{0<=i && i<2} ensures{result==old(a)[i]} {return a[i];}",
    );
    good(
        "fn caller(a:[u16;2])->u16 ensures{result==a[0]} {return first(a);} #[total] fn first(a:[u16;2])->u16 ensures{result==a[0]} {return a[0];}",
    );
}
#[test]
fn narrow_literal_and_index_malformed_mir_fail_closed() {
    use rable_mir::{ExprKind, Terminator, Ty};
    let mut p = mir("fn f()->i8 {return 0;}");
    for b in &mut p.functions[0].blocks {
        if let Terminator::Return(e) = &mut b.terminator {
            e.kind = ExprKind::Int(128);
        }
    }
    assert!(verify(&p).verified.is_none());
    let mut p = mir("fn f(a:[i8;2])->i8 {return a[0];}");
    let mut replaced = false;
    for b in &mut p.functions[0].blocks {
        for stmt in &mut b.statements {
            if let Statement::Assign { value, .. } = stmt
                && let ExprKind::Index(_, idx) = &mut value.kind
            {
                idx.ty = Ty::U8;
                idx.kind = ExprKind::Int(0);
                replaced = true;
            }
        }
        if let Terminator::Return(e) = &mut b.terminator
            && let ExprKind::Index(_, idx) = &mut e.kind
        {
            idx.ty = Ty::U8;
            idx.kind = ExprKind::Int(0);
            replaced = true;
        }
    }
    assert!(replaced, "expected index in lowered MIR");
    assert!(verify(&p).verified.is_none());
}

#[test]
fn narrow_loop_havoc_obeys_type_range_and_termination() {
    good(
        "#[total] fn f(n:u8)->u8 ensures{result==0}{let mut x:u8=n;while x>0 invariant{x>=0} decreases{x}{x=x-1;}return x;}",
    );
}
#[test]
fn unsigned_negation_and_mixed_width_operands_cannot_be_forged() {
    use rable_mir::{BinOp, Expr, ExprKind, Terminator, Ty, UnOp};
    let mut p = mir("fn f()->u8{return 0;}");
    let lit = |ty| Expr {
        ty,
        kind: ExprKind::Int(0),
    };
    for b in &mut p.functions[0].blocks {
        if let Terminator::Return(e) = &mut b.terminator {
            e.kind = ExprKind::Unary(UnOp::Neg, Box::new(lit(Ty::U8)));
        }
    }
    assert!(verify(&p).verified.is_none());
    for b in &mut p.functions[0].blocks {
        if let Terminator::Return(e) = &mut b.terminator {
            e.kind = ExprKind::Binary(BinOp::Add, Box::new(lit(Ty::U8)), Box::new(lit(Ty::I8)));
        }
    }
    assert!(verify(&p).verified.is_none());
}
