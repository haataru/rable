use rable_logic::{Report, Verdict, certify_linear, verify, verify_with_trace};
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
const SIGNED: [(&str, i128, i128, u32); 4] = [
    ("i8", i8::MIN as i128, i8::MAX as i128, 8),
    ("i16", i16::MIN as i128, i16::MAX as i128, 16),
    ("i32", i32::MIN as i128, i32::MAX as i128, 32),
    ("i64", i64::MIN as i128, i64::MAX as i128, 64),
];
const UNSIGNED: [(&str, i128, u32); 4] = [
    ("u8", u8::MAX as i128, 8),
    ("u16", u16::MAX as i128, 16),
    ("u32", u32::MAX as i128, 32),
    ("u64", u64::MAX as i128, 64),
];

#[test]
fn signed_all_widths_complement_arithmetic_right_and_truncated_left() {
    for (ty, lo, hi, width) in SIGNED {
        good(&format!(
            "fn f(x:{ty})->{ty} requires{{x=={lo}}} ensures{{result=={hi}}}{{return ~x;}}"
        ));
        good(&format!(
            "fn f(x:{ty})->{ty} requires{{x=={lo}}} ensures{{result==(-1)}}{{return x >> {};}}",
            width - 1
        ));
        good(&format!(
            "fn f(x:{ty})->{ty} requires{{x==(-1)}} ensures{{result=={lo}}}{{return x << {};}}",
            width - 1
        ));
        good(&format!(
            "fn f(x:{ty})->{ty} requires{{x=={hi}}} ensures{{result==(-2)}}{{return x << 1;}}"
        ));
    }
}
#[test]
fn unsigned_all_widths_complement_logical_right_and_truncated_left() {
    for (ty, hi, width) in UNSIGNED {
        good(&format!(
            "fn f(x:{ty})->{ty} requires{{x=={hi}}} ensures{{result==0}}{{return ~x;}}"
        ));
        good(&format!(
            "fn f(x:{ty})->{ty} requires{{x=={hi}}} ensures{{result==1}}{{return x >> {};}}",
            width - 1
        ));
        good(&format!(
            "fn f(x:{ty})->{ty} requires{{x=={hi}}} ensures{{result=={}}}{{return x << 1;}}",
            hi - 1
        ));
        good(&format!(
            "fn f(x:{ty})->{ty} requires{{x=={hi}}} ensures{{result=={hi}}}{{return x << 0;}}"
        ));
    }
}
#[test]
fn symbolic_same_width_contracts_and_type_bounded_count() {
    for ty in ["i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64"] {
        let width = ty[1..].parse::<u32>().unwrap();
        good(&format!(
            "fn f(x:{ty},y:{ty})->{ty} ensures{{result==(old(x)^old(y))}}{{return x^y;}}"
        ));
        good(&format!(
            "fn f(x:{ty},n:u64)->{ty} requires{{n<{width}}} ensures{{result==(old(x)>>old(n))}}{{return x>>n;}}"
        ));
    }
}
#[test]
fn invalid_shift_count_replays_exact_width_and_huge_scalar() {
    for (ty, width) in [("i8", 8), ("u16", 16), ("i32", 32), ("u64", 64)] {
        for count in [width as u128, u64::MAX as u128] {
            let r = check(&format!(
                "fn f(x:{ty},n:u64)->{ty} requires{{x==1 && n=={count}}}{{return x<<n;}}"
            ));
            assert!(r.verified.is_none());
            let f = r
                .findings
                .iter()
                .find(|f| f.verdict == Verdict::Refuted)
                .unwrap_or_else(|| panic!("{:?}", r.findings));
            assert_eq!(
                f.counterexample,
                [("x".into(), "1".into()), ("n".into(), count.to_string())]
            );
            assert!(f.obligation.contains("Shift"), "{:?}", f);
        }
    }
}
#[test]
fn math_word_domain_and_lazy_guards_checked_separately() {
    good("fn f(x:u8)->bool requires{x==255} ensures{true || ((x+1)&1)==0}{return true;}");
    for s in [
        "fn f(x:u8)->bool requires{x==255} ensures{((x+1)&1)==0}{return true;}",
        "fn f(x:i8)->bool requires{x==127} ensures{(~(x+1))==0}{return true;}",
        "fn f(x:u8)->bool requires{x==1} ensures{(x<<(0-1))==0}{return true;}",
    ] {
        let r = check(s);
        assert!(r.verified.is_none());
        assert!(
            r.findings
                .iter()
                .any(|f| f.verdict == Verdict::Refuted && f.obligation.contains("definedness")),
            "{s}\n{:?}",
            r.findings
        );
    }
    let r = check("fn f(x:u8)->u8 requires{x==255}{return (x+1)&1;}");
    assert!(r.verified.is_none());
    assert!(
        r.findings
            .iter()
            .any(|f| f.verdict == Verdict::Refuted && f.obligation.contains("Overflow")),
        "{:?}",
        r.findings
    );
}
#[test]
fn false_word_postcondition_and_exact_replay() {
    let r = check("fn f(x:i64)->i64 requires{x==(-1)} ensures{result==0}{return x>>63;}");
    let f = r
        .findings
        .iter()
        .find(|f| f.verdict == Verdict::Refuted)
        .unwrap_or_else(|| panic!("{:?}", r.findings));
    assert_eq!(f.counterexample, [("x".into(), "-1".into())]);
}
#[test]
fn invalid_typed_mir_width_signedness_and_count_rejected_even_dead() {
    let p = mir("fn f(x:i8,y:i8)->i8{return x&y;}");
    let f = &p.functions[0];
    let a = f.params[0];
    let b = f.params[1];
    for (op, ty, bt) in [
        (BinOp::BitXor, Ty::I8, Ty::U8),
        (BinOp::BitOr, Ty::U8, Ty::I8),
        (BinOp::Shl, Ty::I8, Ty::I8),
    ] {
        let mut bad = p.clone();
        let f = &mut bad.functions[0];
        let mut dead = f.blocks[0].clone();
        dead.statements.clear();
        dead.terminator = Terminator::Return(Expr {
            ty,
            kind: ExprKind::Binary(
                op,
                Box::new(Expr {
                    ty: Ty::I8,
                    kind: ExprKind::Local(a),
                }),
                Box::new(Expr {
                    ty: bt,
                    kind: ExprKind::Local(b),
                }),
            ),
        });
        f.blocks.push(dead);
        assert!(verify(&bad).verified.is_none());
    }
}
#[test]
fn trace_uses_word_conversion_and_linear_certificate_cannot_claim_bv() {
    let p = mir("fn f(x:u8)->u8 ensures{result==(x|1)} ensures{result>=1}{return x|1;}");
    let (r, trace) = verify_with_trace(&p);
    assert!(r.verified.is_some(), "{:?}", r.findings);
    assert!(trace.iter().any(|q| q.smtlib.contains("int2bv")
        && q.smtlib.contains("bvor")
        && !q.smtlib.contains("bv2int")));
    assert!(trace.iter().any(|q| q.smtlib.contains("bv2int")));
    assert!(certify_linear(&p).is_err());
}
#[test]
fn safe_metadata_flags_pack_and_extract() {
    good(
        "#[total] fn pack(x:u16,flags:u16)->u16 requires{x<256 && flags<256} ensures{result==((x<<8)|flags)}{return (x<<8)|flags;} fn main()->u16 ensures{result==4660}{let word:u16=pack(18,52);assert((word&255)==52);assert((word>>8)==18);return word;}",
    );
}

#[test]
fn linear_profile_rejects_even_unobserved_or_dead_finite_operations() {
    let p = mir("fn f()->u8{return 1|2;}");
    assert!(verify(&p).verified.is_some());
    assert!(matches!(
        certify_linear(&p),
        Err(rable_logic::linear::LinearError::Unsupported(_))
    ));
    let mut p = mir("fn f()->u8{return 0;}");
    let f = &mut p.functions[0];
    let mut block = f.blocks[0].clone();
    block.statements.clear();
    block.terminator = Terminator::Return(Expr {
        ty: Ty::U8,
        kind: ExprKind::Binary(
            BinOp::BitXor,
            Box::new(Expr {
                ty: Ty::U8,
                kind: ExprKind::Int(1),
            }),
            Box::new(Expr {
                ty: Ty::U8,
                kind: ExprKind::Int(2),
            }),
        ),
    });
    f.blocks.push(block);
    assert!(verify(&p).verified.is_some());
    assert!(matches!(
        certify_linear(&p),
        Err(rable_logic::linear::LinearError::Unsupported(_))
    ));
}

#[test]
fn exact_symbolic_word_identities_do_not_need_mixed_theory_search() {
    for (ty, _, _, _) in SIGNED {
        for body in ["x|0", "x^0", "x&(-1)", "x|x", "x&x", "~~x", "x<<0", "x>>0"] {
            good(&format!(
                "fn f(x:{ty})->{ty} ensures{{result==x}}{{return {body};}}"
            ));
        }
        good(&format!(
            "fn f(x:{ty})->{ty} ensures{{result==0}}{{return x^x;}}"
        ));
        good(&format!(
            "fn f(x:{ty})->{ty} ensures{{result==(-1)-x}}{{return x^(-1);}}"
        ));
    }
    for (ty, max, _) in UNSIGNED {
        for body in ["x|0", "x^0", "x|x", "x&x", "~~x", "x<<0", "x>>0"] {
            good(&format!(
                "fn f(x:{ty})->{ty} ensures{{result==x}}{{return {body};}}"
            ));
        }
        good(&format!(
            "fn f(x:{ty})->{ty} ensures{{result==x}}{{return x&{max};}}"
        ));
        good(&format!(
            "fn f(x:{ty})->{ty} ensures{{result=={max}-x}}{{return x^{max};}}"
        ));
        good(&format!(
            "fn f(x:{ty})->{ty} ensures{{result==0}}{{return x^x;}}"
        ));
    }
}

#[test]
fn exact_identity_rewrites_cannot_hide_undefined_mathematical_operands() {
    for expr in ["(x+1)|0", "(x+1)&0", "(x+1)^(x+1)", "(x+1)<<0", "~(x+1)"] {
        let src =
            format!("fn f(x:u8)->bool requires{{x==255}} ensures{{({expr})==0}}{{return true;}}");
        let r = check(&src);
        assert!(r.verified.is_none());
        assert!(
            r.findings
                .iter()
                .any(|f| f.verdict == Verdict::Refuted && f.obligation.contains("definedness")),
            "{src}
{:?}",
            r.findings
        );
    }
}
