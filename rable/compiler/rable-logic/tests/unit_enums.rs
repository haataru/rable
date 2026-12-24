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
const STATES: &str = "enum State { Idle, Ready, Done }";
fn state(src: &str) -> String {
    format!("{STATES}\n{src}")
}

#[test]
fn full_match_proves_exhaustive_last_arm_from_domain() {
    let p = mir(&state(
        "fn f(s:State)->i8 ensures{0<=result && result<=2}{match s{State::Idle=>{return 0;},State::Ready=>{return 1;},State::Done=>{return 2;},}}",
    ));
    let r = verify(&p);
    assert!(r.verified.is_some(), "{:?}", r.findings);
    let c =
        certify_linear(&p).expect("range and equality exhaustive match have linear certificates");
    assert!(!c.certificates().is_empty());
}
#[test]
fn singleton_and_16_variants_have_exact_domains() {
    good("enum One { Only } fn f(s:One)->bool ensures{result}{return s==One::Only;}");
    let names = (0..16)
        .map(|i| format!("V{i}"))
        .collect::<Vec<_>>()
        .join(",");
    let arms = (0..16)
        .map(|i| format!("E::V{i}=>{{return {i};}}"))
        .collect::<Vec<_>>()
        .join(",");
    let src = format!(
        "enum E {{{names}}} fn f(e:E)->i8 ensures{{0<=result && result<=15}}{{match e{{{arms}}}}}"
    );
    good(&src);
}
#[test]
fn enum_helper_result_and_old_are_nominal_symbolic_values() {
    good(&state(
        "#[total] fn next(s:State)->State requires{s==State::Idle} ensures{result==State::Ready && old(s)==State::Idle}{return State::Ready;} fn f(s:State)->bool requires{s==State::Idle} ensures{result}{return next(s)==State::Ready;}",
    ));
    good(&state(
        "#[total] fn identity(s:State)->State ensures{result==old(s)}{return s;} fn f(s:State)->bool ensures{result}{return identity(s)==s;}",
    ));
    let p = mir(&state(
        "#[total] fn identity(s:State)->State ensures{result==old(s)}{return s;} fn f(s:State)->bool ensures{result}{return identity(s)==s;}",
    ));
    assert!(certify_linear(&p).is_ok());
}
#[test]
fn false_enum_post_replay_displays_named_variant_not_raw_tag() {
    let r = check(&state(
        "fn f(s:State)->State requires{s==State::Ready} ensures{result==State::Idle}{return s;}",
    ));
    assert!(r.verified.is_none());
    let f = r
        .findings
        .iter()
        .find(|f| f.verdict == Verdict::Refuted)
        .unwrap_or_else(|| panic!("{:?}", r.findings));
    assert_eq!(f.counterexample, [("s".into(), "Ready".into())]);
}
#[test]
fn failed_enum_call_precondition_replays_named_variant() {
    let r = check(&state(
        "#[total] fn only_ready(s:State)->State requires{s==State::Ready} ensures{result==s}{return s;} fn f(s:State)->bool requires{s==State::Done}{return only_ready(s)==State::Ready;}",
    ));
    assert!(r.verified.is_none());
    let f = r
        .findings
        .iter()
        .find(|f| f.function == "f" && f.verdict == Verdict::Refuted)
        .unwrap_or_else(|| panic!("{:?}", r.findings));
    assert_eq!(f.counterexample, [("s".into(), "Done".into())]);
}
#[test]
fn loop_havoc_retains_enum_domain_and_typed_invariant() {
    good(&state(
        "#[total] fn f()->bool ensures{result}{let mut s:State=State::Idle;let mut n:u8=2;while n>0 invariant{n<=2} invariant{s!=State::Done} decreases{n}{s=State::Ready;n=n-1;} return s!=State::Done;}",
    ));
}
#[test]
fn malformed_enum_tags_and_layouts_even_in_dead_mir_are_rejected() {
    let p = mir(&state("fn f(s:State)->State {return s;}"));
    let mut bad = p.clone();
    let f = &mut bad.functions[0];
    let mut block = f.blocks[0].clone();
    block.terminator = Terminator::Return(Expr {
        ty: f.ret.clone(),
        kind: ExprKind::EnumVariant(3),
    });
    f.blocks.push(block);
    assert!(verify(&bad).verified.is_none());
    let mut bad = p.clone();
    let f = &mut bad.functions[0];
    f.blocks[0].terminator = Terminator::Return(Expr {
        ty: f.ret.clone(),
        kind: ExprKind::Int(0),
    });
    assert!(verify(&bad).verified.is_none());
    let invalid_types = [
        Ty::Enum {
            name: "State".into(),
            variants: vec!["Idle".into(), "Done".into()],
        },
        Ty::Enum {
            name: "Other".into(),
            variants: vec!["X".into(), "X".into()],
        },
        Ty::Enum {
            name: "Other".into(),
            variants: vec![],
        },
        Ty::Enum {
            name: "Other".into(),
            variants: (0..17).map(|i| format!("V{i}")).collect(),
        },
        Ty::Record {
            name: "State".into(),
            fields: vec![("x".into(), Ty::I8)],
        },
        Ty::Array(
            Box::new(Ty::Enum {
                name: "Other".into(),
                variants: vec!["X".into()],
            }),
            1,
        ),
        Ty::Record {
            name: "Other".into(),
            fields: vec![(
                "e".into(),
                Ty::Enum {
                    name: "Nested".into(),
                    variants: vec!["X".into()],
                },
            )],
        },
    ];
    for ty in invalid_types {
        let mut bad = p.clone();
        bad.functions[0].locals.push(rable_mir::Local {
            name: "forged".into(),
            ty,
            mutable: false,
        });
        assert!(verify(&bad).verified.is_none());
    }
}
#[test]
fn enum_arithmetic_cast_and_wrong_nominal_equality_are_not_admitted() {
    let p = mir("enum A { X } enum B { X } fn f(a:A,b:B)->bool{return a==A::X;}");
    let f = &p.functions[0];
    let a = f.params[0];
    let b = f.params[1];
    let a_expr = Expr {
        ty: f.locals[a].ty.clone(),
        kind: ExprKind::Local(a),
    };
    let b_expr = Expr {
        ty: f.locals[b].ty.clone(),
        kind: ExprKind::Local(b),
    };
    for kind in [
        ExprKind::Binary(BinOp::Eq, Box::new(a_expr.clone()), Box::new(b_expr)),
        ExprKind::Binary(
            BinOp::Lt,
            Box::new(a_expr.clone()),
            Box::new(a_expr.clone()),
        ),
        ExprKind::Cast(Box::new(a_expr.clone())),
    ] {
        let mut bad = p.clone();
        bad.functions[0].blocks[0].terminator = Terminator::Return(Expr { ty: Ty::Bool, kind });
        assert!(verify(&bad).verified.is_none());
    }
    let mut p = mir(&state("fn f(s:State)->State{return s;}"));
    p.functions[0].name = "main".into();
    assert!(verify(&p).verified.is_none());
}
#[test]
fn distinct_nominal_enums_do_not_share_call_abi_type() {
    let mut p = mir(
        "enum A { X } enum B { X } fn f(a:A,b:B)->bool{return h(a);} #[total] fn h(a:A)->bool ensures{result}{return true;}",
    );
    let f = &mut p.functions[0];
    let b = f.params[1];
    let bty = f.locals[b].ty.clone();
    for block in &mut f.blocks {
        for stmt in &mut block.statements {
            if let Statement::Call { args, .. } = stmt {
                args[0] = Expr {
                    ty: bty.clone(),
                    kind: ExprKind::Local(b),
                };
            }
        }
    }
    assert!(verify(&p).verified.is_none());
}

#[test]
fn enum_result_fresh_symbols_and_loop_entry_obey_exact_tag_domain() {
    // The result contract is intentionally empty; the proof can use only the
    // canonical enum range, not a fictional value property.
    let p = mir(&state(
        "#[total] fn arbitrary(s:State)->State{return s;} fn f(s:State)->bool ensures{result}{let a:State=arbitrary(s);return a==State::Idle || a==State::Ready || a==State::Done;}",
    ));
    let (r, trace) = rable_logic::verify_with_trace(&p);
    assert!(r.verified.is_some(), "{:?}", r.findings);
    assert!(
        trace
            .iter()
            .filter(|q| q.function == "f")
            .any(|q| q.smtlib.contains("(< v1 3)") || q.smtlib.contains("(< v2 3)"))
    );
}
#[test]
fn ill_typed_enum_guard_cannot_be_forged_in_dead_branch() {
    let mut p = mir(&state("fn f(s:State)->bool{return true;}"));
    let f = &mut p.functions[0];
    let id = f.params[0];
    let s = Expr {
        ty: f.locals[id].ty.clone(),
        kind: ExprKind::Local(id),
    };
    let mut dead = f.blocks[0].clone();
    dead.statements.push(Statement::Check {
        id: 100,
        kind: rable_mir::CheckKind::Assertion,
        predicate: Expr {
            ty: Ty::Bool,
            kind: ExprKind::Fits {
                ty: Ty::I8,
                value: Box::new(s),
            },
        },
        span: rable_mir::Span::default(),
    });
    f.blocks.push(dead);
    assert!(verify(&p).verified.is_none());
}

#[test]
fn match_final_arm_can_be_unreachable_without_a_fabricated_check_id() {
    let p = mir(&state(
        "#[total] fn next(s:State)->State requires{s==State::Ready} ensures{result==State::Done}{return State::Done;} fn main()->i8 ensures{result==2}{let s:State=next(State::Ready);match s{State::Done=>{return 2;},State::Ready=>{return 1;},State::Idle=>{return 0;}}}",
    ));
    let r = verify(&p);
    assert!(r.verified.is_some(), "{:?}", r.findings);
    let main = p.functions.iter().find(|f| f.name == "main").unwrap();
    // A real fallback terminator represents the unmatched branch; no fake
    // proof token is needed for a synthetic check in a dead final arm.
    assert!(
        main.blocks
            .iter()
            .any(|b| matches!(b.terminator, Terminator::Unreachable))
    );
    assert!(
        main.blocks
            .iter()
            .flat_map(|b| &b.statements)
            .all(|s| !matches!(
                s,
                Statement::Check {
                    kind: rable_mir::CheckKind::Assertion,
                    ..
                }
            ))
    );
    // Mutate exact MIR to falsely claim the feasible Done arm unreachable.
    let mut bad = p;
    let main = bad.functions.iter_mut().find(|f| f.name == "main").unwrap();
    let mut changed = false;
    for block in &mut main.blocks {
        if let Terminator::Return(e) = &block.terminator
            && matches!(e.kind, ExprKind::Int(2))
        {
            block.terminator = Terminator::Unreachable;
            changed = true;
        }
    }
    assert!(changed);
    assert!(verify(&bad).verified.is_none());
}
