use rable_logic::kernel::{KernelError, Limits, Term, parse_theorem};

fn parse(source: &str) -> Term {
    parse_theorem(source, Limits::default()).unwrap().proof
}
fn boxed(t: Term) -> Box<Term> {
    Box::new(t)
}

#[test]
fn parses_explicit_identity_and_debruijn_indices() {
    let theorem = parse_theorem(" (theorem id_1\n(pi (sort 0) (pi (var 0) (var 1)))\n(lam (sort 0) (lam (var 0) (var 0))))\n", Limits::default()).unwrap();
    assert_eq!(theorem.name, "id_1");
    assert_eq!(
        theorem.ty,
        Term::Pi(
            boxed(Term::Sort(0)),
            boxed(Term::Pi(boxed(Term::Var(0)), boxed(Term::Var(1))))
        )
    );
    assert_eq!(
        theorem.proof,
        Term::Lam(
            boxed(Term::Sort(0)),
            boxed(Term::Lam(boxed(Term::Var(0)), boxed(Term::Var(0))))
        )
    );
}
#[test]
fn maps_all_constructor_arguments_without_reordering() {
    let cases = [
        (
            "(nat-elim (var 1) zero (var 2) (succ zero))",
            Term::NatElim {
                motive: boxed(Term::Var(1)),
                base: boxed(Term::Zero),
                step: boxed(Term::Var(2)),
                scrutinee: boxed(Term::Succ(boxed(Term::Zero))),
            },
        ),
        (
            "(transport nat zero (succ zero) (var 4) (var 5) (var 6))",
            Term::Transport {
                ty: boxed(Term::Nat),
                from: boxed(Term::Zero),
                to: boxed(Term::Succ(boxed(Term::Zero))),
                motive: boxed(Term::Var(4)),
                proof: boxed(Term::Var(5)),
                value: boxed(Term::Var(6)),
            },
        ),
        (
            "(eq nat zero (succ zero))",
            Term::Eq {
                ty: boxed(Term::Nat),
                lhs: boxed(Term::Zero),
                rhs: boxed(Term::Succ(boxed(Term::Zero))),
            },
        ),
        (
            "(refl nat zero)",
            Term::Refl {
                ty: boxed(Term::Nat),
                value: boxed(Term::Zero),
            },
        ),
        (
            "(pair (sigma nat nat) zero (succ zero))",
            Term::Pair {
                sigma: boxed(Term::Sigma(boxed(Term::Nat), boxed(Term::Nat))),
                first: boxed(Term::Zero),
                second: boxed(Term::Succ(boxed(Term::Zero))),
            },
        ),
        ("(fst (var 3))", Term::Fst(boxed(Term::Var(3)))),
        ("(snd (var 4))", Term::Snd(boxed(Term::Var(4)))),
        (
            "(app (var 0) zero)",
            Term::App(boxed(Term::Var(0)), boxed(Term::Zero)),
        ),
    ];
    for (proof, want) in cases {
        assert_eq!(parse(&format!("(theorem test nat {proof})")), want);
    }
}
#[test]
fn syntax_rejects_malformed_and_unsupported_forms() {
    for source in [
        "",
        "theorem",
        "(theorem x nat)",
        "(theorem x nat zero",
        "(theorem x nat zero))",
        "(theorem x nat zero) (theorem y nat zero)",
        "(theorem x nat zero) ; comment",
        "(theorem 3x nat zero)",
        "(theorem x.y nat zero)",
        "(theorem имя nat zero)",
        "(theorem x nat (sorry))",
        "(theorem x nat hole)",
        "(theorem x nat (zero))",
        "(theorem x nat (var -1))",
        "(theorem x nat (var +1))",
        "(theorem x nat (var 0x1))",
        "(theorem x nat (var 4294967296))",
        "(theorem x nat (sort 1.0))",
        "(theorem x nat (var 1 2))",
        "(theorem x nat (transport nat zero zero zero zero))",
        "(theorem x nat (succ zero zero))",
        "(theorem x nat (succ))",
    ] {
        let err = parse_theorem(source, Limits::default()).expect_err(source);
        assert!(
            matches!(err,KernelError::Invalid(s) if s.starts_with("byte ")),
            "{source}"
        );
    }
}
#[test]
fn positions_are_stable_byte_offsets() {
    let src = "(theorem ok nat (é zero))";
    let err = parse_theorem(src, Limits::default()).unwrap_err();
    assert_eq!(
        err,
        KernelError::Invalid(format!(
            "byte {}: unknown constructor",
            src.find('é').unwrap()
        ))
    );
    let src = "(theorem ok nat zero)\n\t())";
    assert_eq!(
        parse_theorem(src, Limits::default()).unwrap_err(),
        KernelError::Invalid(format!(
            "byte {}: unexpected trailing input",
            src.find("()").unwrap()
        ))
    );
}
#[test]
fn all_limits_are_checked_both_at_entry_and_during_parsing() {
    let limits = Limits::default();
    let source = "(theorem foo (sort 1) (succ zero))";
    for l in [
        Limits {
            max_depth: 0,
            ..limits
        },
        Limits {
            max_nodes: 2,
            ..limits
        },
        Limits { steps: 2, ..limits },
        Limits {
            max_universe: 0,
            ..limits
        },
        Limits {
            max_depth: 257,
            ..limits
        },
        Limits {
            max_nodes: 1_000_001,
            ..limits
        },
        Limits {
            steps: 10_000_001,
            ..limits
        },
        Limits {
            max_universe: 65,
            ..limits
        },
    ] {
        assert!(matches!(
            parse_theorem(source, l),
            Err(KernelError::ResourceLimit(_))
        ));
    }
    assert!(
        parse_theorem(
            source,
            Limits {
                max_depth: 1,
                max_nodes: 3,
                steps: 3,
                max_universe: 1
            }
        )
        .is_ok()
    );
    let nested = format!(
        "(theorem foo nat {}zero{})",
        "(succ ".repeat(600),
        ")".repeat(600)
    );
    assert!(matches!(
        parse_theorem(&nested, limits),
        Err(KernelError::ResourceLimit(_))
    ));
    assert!(matches!(
        parse_theorem(&" ".repeat(8 * 1024 * 1024 + 1), limits),
        Err(KernelError::ResourceLimit(_))
    ));
}

#[test]
fn deepest_admitted_term_is_bounded_and_parses_without_stack_failure() {
    let source = format!(
        "(theorem deepest nat {}zero{})",
        "(succ ".repeat(256),
        ")".repeat(256)
    );
    let limits = Limits {
        max_depth: 256,
        ..Limits::default()
    };
    assert!(parse_theorem(&source, limits).is_ok());
    let source = format!(
        "(theorem too_deep nat {}zero{})",
        "(succ ".repeat(257),
        ")".repeat(257)
    );
    assert!(matches!(
        parse_theorem(&source, limits),
        Err(KernelError::ResourceLimit(_))
    ));
}
