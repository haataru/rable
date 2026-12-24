use rable_logic::{Report, Verdict, verify};
use rable_mir::{Expr, ExprKind, Program, Statement, Terminator, Ty, lower};

const WIDTHS: [(&str, i128, i128); 8] = [
    ("i8", i8::MIN as i128, i8::MAX as i128),
    ("i16", i16::MIN as i128, i16::MAX as i128),
    ("i32", i32::MIN as i128, i32::MAX as i128),
    ("i64", i64::MIN as i128, i64::MAX as i128),
    ("u8", 0, u8::MAX as i128),
    ("u16", 0, u16::MAX as i128),
    ("u32", 0, u32::MAX as i128),
    ("u64", 0, u64::MAX as i128),
];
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
fn refute(src: &str) {
    let r = check(src);
    assert!(r.verified.is_none(), "{src}");
    assert!(
        r.findings.iter().any(|f| f.verdict == Verdict::Refuted),
        "{src}\n{:?}",
        r.findings
    );
}

#[test]
fn all_64_width_transitions_check_every_relevant_boundary() {
    // Exercise both source extrema and target domain transition points.
    // The impossible target endpoints are filtered by the source domain.
    for (from, lo, hi) in WIDTHS {
        for (to, min, max) in WIDTHS {
            let points =
                std::collections::BTreeSet::from([lo, hi, min, max, min - 1, max + 1, 0, 1, -1]);
            for v in points.into_iter().filter(|v| (lo..=hi).contains(v)) {
                let src = format!(
                    "fn f(x:{from})->{to} requires{{x=={v}}} ensures{{result==cast::<{to}>(x)}} {{return cast::<{to}>(x);}}"
                );
                let r = check(&src);
                if (min..=max).contains(&v) {
                    assert!(r.verified.is_some(), "{src}\n{:?}", r.findings);
                } else {
                    assert!(r.verified.is_none(), "{src}");
                    assert!(
                        r.findings.iter().any(|f| f.verdict == Verdict::Refuted
                            && f.counterexample == [("x".into(), v.to_string())]),
                        "{src}\n{:?}",
                        r.findings
                    );
                }
            }
        }
    }
}

#[test]
fn unsigned_high_to_signed_rejected_and_widening_proved() {
    refute("fn f(x:u64)->i64 requires{x>9223372036854775807}{return cast::<i64>(x);}");
    good("fn f(x:u8)->i64 ensures{result==cast::<i64>(x)}{return cast::<i64>(x);}");
    good("fn f(x:i8)->i64 ensures{result==cast::<i64>(x)}{return cast::<i64>(x);}");
}
#[test]
fn contract_cast_is_partial_in_math_mode() {
    refute("fn f(x:i64)->i64 requires{x==256} ensures{cast::<u8>(x)==0}{return x;}");
    good(
        "fn f(x:i64)->i64 requires{0<=x && x<=255} ensures{cast::<i64>(cast::<u8>(x))==result} {return x;}",
    );
    good("fn f(x:i64)->i64 ensures{x<0 || x>255 || cast::<i64>(cast::<u8>(x))==x}{return x;}");
    refute("fn f(x:i64)->i64 requires{cast::<u8>(x)==0}{return x;}");
}
#[test]
fn widening_keeps_mathematical_subexpressions_but_does_not_save_machine_overflow() {
    good("fn f(x:i8)->i16 requires{x==127} ensures{result==cast::<i16>(x+1)} {return 128;}");
    refute(
        "fn f(x:i8)->i16 requires{x==127} ensures{result==cast::<i16>(x+1)} {return cast::<i16>(x+1);}",
    );
    good("fn f(x:i8)->i16 ensures{result==cast::<i16>(x)+1} {return cast::<i16>(x)+1;}");
}
#[test]
fn quantified_casts_and_array_index_promotion_require_definedness() {
    good("fn f()->u8 ensures{forall k:i16 in 0..256 {cast::<u8>(k)<=255}} {return 0;}");
    refute("fn f()->u8 ensures{forall k:i16 in 0..257 {cast::<u8>(k)<=255}} {return 0;}");
    good(
        "fn f(a:[i16;2],i:u8)->i16 requires{i<2} ensures{result==a[cast::<u64>(i)]}{return a[cast::<u64>(i)];}",
    );
}
#[test]
fn modular_cast_postconditions_are_substituted_only_after_proof() {
    good(
        "fn f(x:u8)->i16 ensures{result==cast::<i16>(x)} {return widen(x);} #[total] fn widen(x:u8)->i16 ensures{result==cast::<i16>(old(x))}{return cast::<i16>(x);}",
    );
    let r = check(
        "fn f(x:i16)->u8 {return narrow(x);} #[total] fn narrow(x:i16)->u8 requires{0<=x && x<=255} ensures{result==cast::<u8>(x)} {return cast::<u8>(x);}",
    );
    assert!(r.verified.is_none());
    assert!(r.findings.iter().any(|f| f.function == "f"
        && f.verdict == Verdict::Refuted
        && f.obligation.contains("call narrow requires")));
}
#[test]
fn implicit_cast_guard_cannot_be_removed_by_forging_mir() {
    let mut p = mir("fn f(x:i16)->u8 requires{x==256}{return cast::<u8>(x);}");
    for b in &mut p.functions[0].blocks {
        b.statements
            .retain(|s| !matches!(s, Statement::Check { .. }));
    }
    let r = verify(&p);
    assert!(r.verified.is_none());
    assert!(
        r.findings
            .iter()
            .any(|f| f.verdict == Verdict::Refuted
                && f.counterexample == [("x".into(), "256".into())]),
        "{:?}",
        r.findings
    );
}
#[test]
fn malformed_cast_and_fits_fail_closed() {
    let mut p = mir("fn f()->u8{return 0;}");
    for b in &mut p.functions[0].blocks {
        if let Terminator::Return(e) = &mut b.terminator {
            e.kind = ExprKind::Cast(Box::new(Expr {
                ty: Ty::Bool,
                kind: ExprKind::Bool(false),
            }));
        }
    }
    assert!(verify(&p).verified.is_none());
    let mut p = mir("fn f()->u8{return 0;}");
    p.functions[0].ensures.push(Expr {
        ty: Ty::Bool,
        kind: ExprKind::Fits {
            ty: Ty::Bool,
            value: Box::new(Expr {
                ty: Ty::I16,
                kind: ExprKind::Int(0),
            }),
        },
    });
    assert!(verify(&p).verified.is_none());
    p.functions[0].ensures.clear();
    p.functions[0].ensures.push(Expr {
        ty: Ty::Bool,
        kind: ExprKind::Fits {
            ty: Ty::U8,
            value: Box::new(Expr {
                ty: Ty::Bool,
                kind: ExprKind::Bool(false),
            }),
        },
    });
    assert!(verify(&p).verified.is_none());
    p.functions[0].ensures.clear();
    // Generalized cross-width Fits is valid in Math only.
    p.functions[0].ensures.push(Expr {
        ty: Ty::Bool,
        kind: ExprKind::Fits {
            ty: Ty::U8,
            value: Box::new(Expr {
                ty: Ty::I16,
                kind: ExprKind::Int(255),
            }),
        },
    });
    assert!(verify(&p).verified.is_some());
}
