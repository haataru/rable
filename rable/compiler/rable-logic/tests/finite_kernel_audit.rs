//! Independent finite inductive kernel audit. These tests use the public
//! checker on explicit raw or named terms, not internal normalization.
use rable_logic::kernel::{KernelError, Limits, Term, check_closed, infer_closed, parse_theorem};
use rable_logic::surface::check_module;

fn check_raw(source: &str) {
    let theorem = parse_theorem(source, Limits::default())
        .unwrap_or_else(|e| panic!("theorem syntax {e}: {source}"));
    check_closed(&theorem.proof, &theorem.ty, Limits::default())
        .unwrap_or_else(|e| panic!("theorem {e}: {source}"));
}
fn reject_raw(source: &str) {
    let theorem = parse_theorem(source, Limits::default())
        .unwrap_or_else(|e| panic!("ill-typed theorem should parse: {e}: {source}"));
    assert!(
        matches!(
            check_closed(&theorem.proof, &theorem.ty, Limits::default()),
            Err(KernelError::Invalid(_))
        ),
        "malformed typing premise unexpectedly admitted/exhausted: {source}"
    );
}
fn check_named(source: &str) {
    let module = check_module(source, Limits::default())
        .unwrap_or_else(|e| panic!("module should check: {e}: {source}"));
    for declaration in &module.declarations {
        check_closed(&declaration.value, &declaration.ty, Limits::default())
            .unwrap_or_else(|e| panic!("elaboration not closed {}: {e}", declaration.name));
    }
}

#[test]
fn explicit_debruijn_capture_across_bool_unit_motives_and_all_children() {
    // In the Bool motive's body, four variables intervene: q,b,y,x.
    // The branch terms instead refer to x/y under b, not under motive q.
    check_raw(
        "(theorem choose
          (pi (sort 0) (pi (var 0) (pi (var 1) (pi bool (var 3)))))
          (lam (sort 0) (lam (var 0) (lam (var 1) (lam bool
            (bool-elim (lam bool (var 4)) (var 1) (var 2) (var 0)))))))",
    );
    check_raw(
        "(theorem recover
          (pi (sort 0) (pi (var 0) (pi unit (var 2))))
          (lam (sort 0) (lam (var 0) (lam unit
            (unit-elim (lam unit (var 3)) (var 1) (var 0))))))",
    );
    check_named(
        "(module capture
          (def choose (pi A (sort 0) (pi x A (pi y A (pi b bool A))))
            (lam A (sort 0) (lam x A (lam y A (lam b bool
              (bool-elim (lam q bool A) y x b))))))
          (def recover (pi A (sort 0) (pi x A (pi u unit A)))
            (lam A (sort 0) (lam x A (lam u unit
              (unit-elim (lam q unit A) x u)))))
          (theorem selectFalse
            (eq nat (app (app (app (app choose nat) zero) (succ zero)) false) (succ zero))
            (refl nat (succ zero)))
          (theorem selectTrue
            (eq nat (app (app (app (app choose nat) zero) (succ zero)) true) zero)
            (refl nat zero))
          (theorem unitCase
            (eq nat (app (app (app recover nat) (succ zero)) star) (succ zero))
            (refl nat (succ zero))))",
    );
    // Incorrect cutoff: (var 3) is x, not A in the Bool motive.
    reject_raw(
        "(theorem captures
          (pi (sort 0) (pi (var 0) (pi (var 1) (pi bool (var 3)))))
          (lam (sort 0) (lam (var 0) (lam (var 1) (lam bool
            (bool-elim (lam bool (var 3)) (var 1) (var 2) (var 0)))))))",
    );
}

#[test]
fn true_dependent_motive_and_open_transport_preserve_finite_index() {
    // P(false)=Nat, P(true)=Eq Nat zero zero. The type family itself
    // uses elimination into Sort(0), not a constant result type.
    check_named(
        "(module dependent
          (def Family (pi b bool (sort 0))
            (lam b bool
              (bool-elim (lam q bool (sort 0)) nat (eq nat zero zero) b)))
          (def select (pi b bool (app Family b))
            (lam b bool (bool-elim Family zero (refl nat zero) b)))
          (theorem falseCase (app Family false) zero)
          (theorem trueCase (app Family true) (refl nat zero))
          (def keep (pi b bool (app Family b))
            (lam b bool
              (transport bool b b Family (refl bool b) (app select b))))
          (def move
            (pi b bool (pi c bool (pi evidence (eq bool b c)
              (pi x (app Family b) (app Family c)))))
            (lam b bool (lam c bool (lam evidence (eq bool b c)
              (lam x (app Family b) (transport bool b c Family evidence x))))))
          (theorem openTransportReduction
            (eq nat (app (app (app (app move false) false) (refl bool false)) zero) zero)
            (refl nat zero)))",
    );
    // Genuine dependence on an ambient n as well as a finite index.
    check_named(
        "(module ambient
          (def P (pi n nat (pi b bool (sort 0)))
            (lam n nat (lam b bool
              (bool-elim (lam q bool (sort 0)) nat (eq nat n n) b))))
          (def chosen (pi n nat (pi b bool (app (app P n) b)))
            (lam n nat (lam b bool (bool-elim (app P n) n (refl nat n) b))))
          (theorem chooseAmbientFalse
            (eq nat (app (app chosen (succ zero)) false) (succ zero))
            (refl nat (succ zero)))
          (theorem chooseAmbientTrue
            (eq nat (succ zero) (succ zero))
            (app (app chosen (succ zero)) true)))",
    );
}

#[test]
fn typecheck_all_premises_even_if_iota_would_discard_invalid_branch() {
    for source in [
        "(theorem bad nat (bool-elim (lam bool nat) zero true false))",
        "(theorem bad nat (bool-elim (lam bool nat) false zero true))",
        "(theorem bad nat (bool-elim (lam bool nat) zero (var 100) false))",
        "(theorem bad nat (bool-elim (lam nat nat) zero zero true))",
        "(theorem bad nat (bool-elim (lam bool zero) zero zero true))",
        "(theorem bad nat (bool-elim (lam bool nat) zero zero star))",
        "(theorem bad nat (unit-elim (lam unit nat) true star))",
        "(theorem bad nat (unit-elim (lam bool nat) zero star))",
        "(theorem bad nat (unit-elim (lam unit zero) zero star))",
        "(theorem bad nat (unit-elim (lam unit nat) zero true))",
        // P false=Nat, P true=Eq Nat zero zero; branches deliberately swapped.
        "(theorem bad nat
            (bool-elim (lam bool (bool-elim (lam bool (sort 0)) nat (eq nat zero zero) (var 0)))
              (refl nat zero) zero false))",
        // No universe cumulativity: Sort(0):Sort(1), not Sort(0).
        "(theorem bad (sort 0) (bool-elim (lam bool (sort 0)) nat (sort 0) false))",
    ] {
        reject_raw(source);
    }
    check_raw("(theorem valid (sort 0) (bool-elim (lam bool (sort 0)) nat unit true))");
    check_raw("(theorem valid (sort 0) (unit-elim (lam unit (sort 0)) bool star))");
}

#[test]
fn empty_can_eliminate_only_actual_neutral_empty_and_neither_fabricates_nor_iota_reduces() {
    check_raw(
        "(theorem absurd (pi empty nat)
          (lam empty (empty-elim (lam empty nat) (var 0))))",
    );
    check_raw(
        "(theorem absurdDependent (pi empty (eq empty (var 0) (var 0)))
          (lam empty (empty-elim (lam empty (eq empty (var 0) (var 0))) (var 0))))",
    );
    for s in [
        "(theorem bad nat (empty-elim (lam empty nat) star))",
        "(theorem bad nat (empty-elim (lam empty nat) true))",
        "(theorem bad nat (empty-elim (lam empty nat) zero))",
        "(theorem bad empty (empty-elim (lam empty empty) false))",
        "(theorem bad empty star)",
        "(theorem bad (pi empty nat)
           (lam empty (empty-elim (lam bool nat) (var 0))))",
        "(theorem bad (pi empty nat)
           (lam empty (empty-elim (lam empty zero) (var 0))))",
        // Context has a neutral Empty variable; there is no constructor
        // iota rule capable of reducing its elimination to zero.
        "(theorem bad (pi empty
           (eq nat (empty-elim (lam empty nat) (var 0)) zero))
           (lam empty (refl nat zero)))",
        // Bool and Unit also retain neutral eliminators; no extra eta.
        "(theorem bad (pi bool (eq nat (bool-elim (lam bool nat) zero zero (var 0)) zero))
           (lam bool (refl nat zero)))",
        "(theorem bad (pi unit (eq nat (unit-elim (lam unit nat) zero (var 0)) zero))
           (lam unit (refl nat zero)))",
    ] {
        reject_raw(s);
    }
    // A proposition in an impossible context can still be established by
    // actual empty elimination at its dependent type, but *not* by refl.
    check_raw(
        "(theorem actualAbsurd
           (pi empty (eq nat zero (succ zero)))
           (lam empty (empty-elim (lam empty (eq nat zero (succ zero))) (var 0))))",
    );
}

#[test]
fn sigma_and_unit_elimination_under_nested_dependent_binders() {
    check_named(
        "(module dependentPair
          (def P (pi b bool (sort 0))
            (lam b bool (bool-elim (lam q bool (sort 0)) nat unit b)))
          (def makeTrue (sigma b bool (app P b))
            (pair (sigma b bool (app P b)) true star))
          (def makeFalse (sigma b bool (app P b))
            (pair (sigma b bool (app P b)) false (succ zero)))
          (theorem firstTrue (eq bool (fst makeTrue) true) (refl bool true))
          (theorem secondTrue (eq unit (snd makeTrue) star) (refl unit star))
          (theorem secondFalse (eq nat (snd makeFalse) (succ zero)) (refl nat (succ zero)))
          (def familyUnit (pi u unit (sort 0))
            (lam u unit (unit-elim (lam q unit (sort 0)) nat u)))
          (def useUnit (pi u unit (app familyUnit u))
            (lam u unit (unit-elim familyUnit (succ zero) u)))
          (theorem reduceUnit (eq nat (app useUnit star) (succ zero))
            (refl nat (succ zero))))",
    );
}

#[test]
fn raw_and_named_syntax_reject_reserved_names_wrong_arities_and_missing_scopes() {
    for source in [
        "(theorem bad nat (bool-elim (lam bool nat) zero false))",
        "(theorem bad nat (unit-elim (lam unit nat) zero star star))",
        "(theorem bad nat (empty-elim (lam empty nat)))",
    ] {
        assert!(
            parse_theorem(source, Limits::default()).is_err(),
            "{source}"
        );
    }
    // A raw theorem's label is nonsemantic and cannot introduce a name.
    // The corresponding keyword is reserved in the named module grammar.
    check_raw("(theorem true bool true)");
    for source in [
        "(module reserved (def bool (sort 0) nat))",
        "(module reserved (def star unit star))",
        "(module reserved (def f (pi true bool bool) (lam true bool true)))",
        "(module bad (def f nat (bool-elim (lam q bool nat) zero q false)))",
        "(module bad (def f nat (unit-elim (lam q unit nat) q star)))",
        "(module bad (def f nat (empty-elim (lam q empty nat) q)))",
    ] {
        assert!(
            matches!(
                check_module(source, Limits::default()),
                Err(KernelError::Invalid(_))
            ),
            "{source}"
        );
    }
    // A lexical binder may shadow an ordinary earlier named definition;
    // its bound body still gets the right value after finite elimination.
    check_named(
        "(module shadow
          (def x nat zero)
          (def f (pi x nat (pi u unit nat))
             (lam x nat (lam u unit (unit-elim (lam q unit nat) x u))))
          (theorem scoped (eq nat (app (app f (succ zero)) star) (succ zero))
             (refl nat (succ zero)))
          (theorem global (eq nat x zero) (refl nat zero)))",
    );
}

#[test]
fn finite_terms_share_resource_and_scope_budgets_without_accepting_partial_reductions() {
    let text = "(theorem finite
        (eq nat (bool-elim (lam bool nat) zero (succ zero) true) (succ zero))
        (refl nat (succ zero)))";
    let t = parse_theorem(text, Limits::default()).unwrap();
    check_closed(&t.proof, &t.ty, Limits::default()).unwrap();
    for limits in [
        Limits {
            steps: 0,
            ..Limits::default()
        },
        Limits {
            steps: 10,
            ..Limits::default()
        },
        Limits {
            max_nodes: 3,
            ..Limits::default()
        },
        Limits {
            max_depth: 1,
            ..Limits::default()
        },
        Limits {
            max_universe: 65,
            ..Limits::default()
        },
    ] {
        assert!(
            matches!(
                check_closed(&t.proof, &t.ty, limits),
                Err(KernelError::ResourceLimit(_))
            ),
            "{limits:?}"
        );
    }
    let universe = parse_theorem(
        "(theorem universe (sort 0) (bool-elim (lam bool (sort 0)) nat unit true))",
        Limits::default(),
    )
    .unwrap();
    assert!(matches!(
        check_closed(
            &universe.proof,
            &universe.ty,
            Limits {
                max_universe: 0,
                ..Limits::default()
            }
        ),
        Err(KernelError::ResourceLimit(_))
    ));
    assert!(matches!(
        infer_closed(&Term::Var(u32::MAX), Limits::default()),
        Err(KernelError::Invalid(_))
    ));
}
