//! Explicit closed finite-inductive proofs; the checker, not automation, is
//! the authority. All terms below are original constructions.
use rable_logic::kernel::{KernelError, Limits, Term, check_closed, infer_closed, parse_theorem};
use rable_logic::surface::check_module;
fn valid(source: &str) {
    let t = parse_theorem(source, Limits::default()).expect("valid theorem syntax");
    check_closed(&t.proof, &t.ty, Limits::default()).unwrap_or_else(|e| panic!("{}: {e}", t.name));
}
fn invalid(source: &str) {
    let t = parse_theorem(source, Limits::default()).expect("negative theorem parses");
    assert!(
        matches!(
            check_closed(&t.proof, &t.ty, Limits::default()),
            Err(KernelError::Invalid(_))
        ),
        "{source}"
    );
}
#[test]
fn exact_primitive_types_and_distinct_constructors() {
    for t in [Term::Bool, Term::Unit, Term::Empty] {
        assert_eq!(infer_closed(&t, Limits::default()).unwrap(), Term::Sort(0));
    }
    for t in [Term::True, Term::False] {
        assert_eq!(infer_closed(&t, Limits::default()).unwrap(), Term::Bool);
    }
    assert_eq!(
        infer_closed(&Term::Star, Limits::default()).unwrap(),
        Term::Unit
    );
    invalid("(theorem no (eq bool true false) (refl bool true))");
    invalid("(theorem no empty star)");
    invalid("(theorem no bool star)");
    invalid("(theorem no unit true)");
    invalid("(theorem no (sort 1) bool)");
}
#[test]
fn bool_iota_reduces_correct_constructor_and_never_conflates_branches() {
    valid(
        "(theorem false-case (eq nat (bool-elim (lam bool nat) zero (succ zero) false) zero) (refl nat zero))",
    );
    valid(
        "(theorem true-case (eq nat (bool-elim (lam bool nat) zero (succ zero) true) (succ zero)) (refl nat (succ zero)))",
    );
    invalid(
        "(theorem swapped (eq nat (bool-elim (lam bool nat) zero (succ zero) true) zero) (refl nat zero))",
    );
}
#[test]
fn all_premises_checked_even_when_normalization_would_discard_branch() {
    invalid("(theorem discard nat (bool-elim (lam bool nat) zero true false))");
    invalid("(theorem discard nat (bool-elim (lam bool nat) false zero true))");
    invalid("(theorem wrong-domain nat (bool-elim (lam nat nat) zero zero false))");
    invalid("(theorem wrong-codomain nat (bool-elim (lam bool zero) zero zero false))");
    invalid("(theorem wrong-scrutinee nat (bool-elim (lam bool nat) zero zero star))");
    invalid("(theorem wrong-unit nat (unit-elim (lam bool nat) zero star))");
    invalid("(theorem wrong-unit-case nat (unit-elim (lam unit nat) true star))");
    invalid("(theorem wrong-unit-value nat (unit-elim (lam unit nat) zero false))");
    invalid("(theorem wrong-empty nat (empty-elim (lam empty nat) zero))");
}
#[test]
fn genuine_dependent_motive_selects_different_types() {
    // P(false)=Nat, P(true)=Eq Nat zero zero. Case values must obey
    // their specialized motive, not merely share a common chosen type.
    valid(
        "(theorem dependent-false nat (bool-elim (lam bool (bool-elim (lam bool (sort 0)) nat (eq nat zero zero) (var 0))) zero (refl nat zero) false))",
    );
    valid(
        "(theorem dependent-true (eq nat zero zero) (bool-elim (lam bool (bool-elim (lam bool (sort 0)) nat (eq nat zero zero) (var 0))) zero (refl nat zero) true))",
    );
    invalid("(theorem wrong-dependent nat (bool-elim (lam bool (bool-elim (lam bool (sort 0)) nat (eq nat zero zero) (var 0))) zero zero false))
");
}
#[test]
fn local_binder_capture_and_neutral_do_not_forge_definitional_equality() {
    // λ a:Nat. λ b:Bool. select a (succ a), with result containing a
    // free occurrence through the eliminator's explicit motive/branches.
    valid(
        "(theorem capture (pi nat (eq nat (app (lam bool (bool-elim (lam bool nat) (var 1) (succ (var 1)) (var 0))) false) (var 0))) (lam nat (refl nat (var 0))))",
    );
    invalid(
        "(theorem neutral (pi bool (eq nat (bool-elim (lam bool nat) zero (succ zero) (var 0)) zero)) (lam bool (refl nat zero)))",
    );
    invalid("(theorem neutral-unit (pi unit (eq unit (var 0) star)) (lam unit (refl unit star)))");
    valid(
        "(theorem unit-eta (pi unit (eq unit (var 0) star)) (lam unit (unit-elim (lam unit (eq unit (var 0) star)) (refl unit star) (var 0))))",
    );
}
#[test]
fn empty_eliminates_only_real_inhabitants_and_stays_neutral() {
    valid(
        "(theorem abs (pi (sort 0) (pi empty (var 1))) (lam (sort 0) (lam empty (empty-elim (lam empty (var 2)) (var 0)))))",
    );
    valid(
        "(theorem dep (pi empty (eq empty (var 0) (var 0))) (lam empty (empty-elim (lam empty (eq empty (var 0) (var 0))) (var 0))))",
    );
    invalid(
        "(theorem neutral-empty (pi empty (eq nat (empty-elim (lam empty nat) (var 0)) zero)) (lam empty (refl nat zero)))",
    );
    invalid("(theorem invalid-empty nat (empty-elim (lam empty nat) (var 0)))");
}
#[test]
fn transport_over_finite_type_uses_exact_equality_and_family() {
    valid(
        "(theorem transport-finite (pi bool (pi (eq bool true (var 0)) (bool-elim (lam bool (sort 0)) empty unit (var 1)))) (lam bool (lam (eq bool true (var 0)) (transport bool true (var 1) (lam bool (bool-elim (lam bool (sort 0)) empty unit (var 0))) (var 0) star))))",
    );
    invalid(
        "(theorem bad empty (transport bool true false (lam bool (bool-elim (lam bool (sort 0)) empty unit (var 0))) (refl bool true) star))",
    );
}
#[test]
fn named_modules_prove_finite_type_theorems_with_checked_previous_definitions() {
    let src = r#"(module finite
      (def negate (pi b bool bool)
        (lam b bool (bool-elim (lam k bool bool) true false b)))
      (theorem negate-twice (pi b bool (eq bool (app negate (app negate b)) b))
        (lam b bool (bool-elim (lam k bool (eq bool (app negate (app negate k)) k)) (refl bool false) (refl bool true) b)))
      (def tag-type (pi b bool (sort 0))
        (lam b bool (bool-elim (lam k bool (sort 0)) empty unit b)))
      (theorem true-not-false (pi e (eq bool true false) empty)
        (lam e (eq bool true false) (transport bool true false tag-type e star)))
      (theorem unit-eta (pi u unit (eq unit u star))
        (lam u unit (unit-elim (lam k unit (eq unit k star)) (refl unit star) u)))
      (theorem absurd (pi A (sort 0) (pi e empty A))
        (lam A (sort 0) (lam e empty (empty-elim (lam k empty A) e))))
    )"#;
    let checked = check_module(src, Limits::default()).expect("finite module");
    assert_eq!(checked.declarations.len(), 6);
    for src in [
        "(module bad (def false bool true))",
        "(module bad (def d (pi star unit unit) (lam star unit star)))",
        "(module bad (def first bool later) (def later bool true))",
        "(module bad (def loop bool loop))",
        "(module bad (theorem no (eq bool true false) (refl bool true)))",
        "(module bad (def branch nat (bool-elim (lam t bool nat) zero false false)) (theorem leaked nat branch))",
    ] {
        assert!(check_module(src, Limits::default()).is_err(), "{src}");
    }
}
#[test]
fn raw_parser_exact_arity_unknown_atom_and_resource_bounds() {
    for src in [
        "(theorem b nat (bool-elim (lam bool nat) zero false))",
        "(theorem b nat (unit-elim (lam unit nat) zero star true))",
        "(theorem b nat (empty-elim (lam empty nat)))",
        "(theorem b empty absurd)",
    ] {
        assert!(parse_theorem(src, Limits::default()).is_err());
    }
    let source = "(theorem x nat (bool-elim (lam bool nat) zero (succ zero) false))";
    let t = parse_theorem(source, Limits::default()).unwrap();
    let lim = Limits {
        steps: 3,
        ..Limits::default()
    };
    assert!(matches!(
        check_closed(&t.proof, &t.ty, lim),
        Err(KernelError::ResourceLimit(_))
    ));
    assert!(matches!(
        parse_theorem(source, lim),
        Err(KernelError::ResourceLimit(_))
    ));
    let lim = Limits {
        max_universe: 0,
        ..Limits::default()
    };
    let motive = Term::Lam(Box::new(Term::Bool), Box::new(Term::Sort(0)));
    let t = Term::BoolElim {
        motive: Box::new(motive),
        false_case: Box::new(Term::Unit),
        true_case: Box::new(Term::Empty),
        scrutinee: Box::new(Term::False),
    };
    assert!(matches!(
        infer_closed(&t, lim),
        Err(KernelError::ResourceLimit(_))
    ));
}
#[test]
fn self_application_cannot_make_finite_elimination_diverge() {
    invalid(
        "(theorem invalid nat (bool-elim (lam bool nat) zero (app (lam bool (app (var 0) (var 0))) false) false))",
    );
}
