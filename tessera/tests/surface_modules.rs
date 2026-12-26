//! Independent integration tests of named modules, elaborated closed terms,
//! and the proof-kernel trust boundary.
use tessera::kernel::{KernelError, Limits, Term, check_closed};
use tessera::surface::{CheckedModule, check_module};

fn check(source: &str) -> CheckedModule {
    let checked = check_module(source, Limits::default())
        .unwrap_or_else(|e| panic!("module should check: {e}\n{source}"));
    // The returned elaborated declarations must be closed terms, independent
    // of the surface symbol table or any earlier kernel call.
    for d in &checked.declarations {
        check_closed(&d.value, &d.ty, Limits::default())
            .unwrap_or_else(|e| panic!("closed declaration {}: {e}", d.name));
    }
    checked
}
fn reject(source: &str) {
    assert!(
        matches!(
            check_module(source, Limits::default()),
            Err(KernelError::Invalid(_))
        ),
        "small malformed module must be rejected (not admitted or exhausted): {source}"
    );
}
fn v(i: u32) -> Term {
    Term::Var(i)
}
fn pi(a: Term, b: Term) -> Term {
    Term::Pi(Box::new(a), Box::new(b))
}
fn lam(a: Term, b: Term) -> Term {
    Term::Lam(Box::new(a), Box::new(b))
}
fn app(f: Term, x: Term) -> Term {
    Term::App(Box::new(f), Box::new(x))
}
fn eq_n(a: Term, b: Term) -> Term {
    Term::Eq {
        ty: Box::new(Term::Nat),
        lhs: Box::new(a),
        rhs: Box::new(b),
    }
}

#[test]
fn lexical_shadowing_introduces_the_binder_after_its_domain() {
    let m = check(
        "
        (module scope
          (def T (sort 0) nat)
          (def keep (pi T T (pi x nat nat))
            (lam T T (lam x nat T)))
          (def shadow (pi n nat (pi n (eq nat n n) nat))
            (lam n nat (lam n (eq nat n n) zero)))
          (theorem globalTypeUnchanged (eq (sort 0) T nat) (refl (sort 0) nat)))
    ",
    );
    assert_eq!(m.name, "scope");
    assert_eq!(m.declarations.len(), 4);
    assert_eq!(
        m.declarations[1].ty,
        pi(Term::Nat, pi(Term::Nat, Term::Nat))
    );
    assert_eq!(
        m.declarations[1].value,
        lam(Term::Nat, lam(Term::Nat, v(1)))
    );
    let dependent_domain = eq_n(v(0), v(0));
    assert_eq!(
        m.declarations[2].ty,
        pi(Term::Nat, pi(dependent_domain.clone(), Term::Nat))
    );
    assert_eq!(
        m.declarations[2].value,
        lam(Term::Nat, lam(dependent_domain, Term::Zero))
    );
}

#[test]
fn checked_global_values_remain_closed_under_new_binders() {
    let m = check(
        "
        (module globals
          (def closed (pi a nat (pi b nat nat))
            (lam a nat (lam b nat a)))
          (def lifted (pi x nat (pi y nat nat))
            (lam x nat (app closed x)))
          (theorem witness (eq nat (app (app lifted (succ zero)) zero) (succ zero))
            (refl nat (succ zero)))
          (theorem reuse (eq nat (succ zero) (succ zero)) witness))
    ",
    );
    let expected = lam(Term::Nat, lam(Term::Nat, v(1)));
    assert_eq!(m.declarations[0].value, expected);
    assert_eq!(m.declarations[1].value, lam(Term::Nat, app(expected, v(0))));
    assert!(m.declarations[2].theorem && m.declarations[3].theorem);
    assert!(!m.declarations[0].theorem && !m.declarations[1].theorem);

    // Reusing a global of the same name as a binder sees its *scope*, not
    // merely whichever name was last inserted into the module.
    let m = check(
        "
       (module shadow
         (def item nat (succ zero))
         (def scoped (pi item nat nat) (lam item nat item))
         (theorem outside (eq nat item (succ zero)) (refl nat (succ zero))))
    ",
    );
    assert_eq!(m.declarations[1].value, lam(Term::Nat, v(0)));
}

#[test]
fn dependent_families_abstract_types_and_checked_theorem_reuse() {
    check(
        "
        (module dependent
          (def identity (pi A (sort 0) (pi x A A))
            (lam A (sort 0) (lam x A x)))
          (def compose
            (pi A (sort 0) (pi B (sort 0) (pi C (pi b B (sort 0))
              (pi f (pi a A B) (pi g (pi b B (app C b)) (pi a A (app C (app f a))))))))
            (lam A (sort 0) (lam B (sort 0) (lam C (pi b B (sort 0))
              (lam f (pi a A B) (lam g (pi b B (app C b)) (lam a A (app g (app f a)))))))))
          (theorem zeroIdentity (eq nat (app (app identity nat) zero) zero)
            (refl nat zero))
          (theorem zeroAgain (eq nat zero zero) zeroIdentity)
        )
    ",
    );
}

#[test]
fn dependent_sigma_and_induction_with_transported_hypothesis() {
    check(
        "
        (module collections
          (def witnessT (sort 0) (sigma n nat (eq nat n n)))
          (def pack (pi n nat witnessT)
            (lam n nat (pair witnessT n (refl nat n))))
          (theorem packedProof (eq nat (succ zero) (succ zero))
            (snd (app pack (succ zero))))
          (theorem packedFst (eq nat (fst (app pack zero)) zero)
            (refl nat zero))
          (def add (pi a nat (pi b nat nat))
            (lam a nat (lam b nat
              (nat-elim (lam k nat nat) a (lam k nat (lam ih nat (succ ih))) b))))
          (theorem addZero (pi a nat (eq nat (app (app add a) zero) a))
            (lam a nat (refl nat a)))
          (theorem zeroAdd (pi n nat (eq nat (app (app add zero) n) n))
            (lam n nat
              (nat-elim
                (lam k nat (eq nat (app (app add zero) k) k))
                (refl nat zero)
                (lam k nat (lam ih (eq nat (app (app add zero) k) k)
                  (transport nat (app (app add zero) k) k
                    (lam j nat (eq nat (succ (app (app add zero) k)) (succ j)))
                    ih
                    (refl nat (succ (app (app add zero) k))))))
                n)))
        )
    ",
    );
}

#[test]
fn generic_transport_preserves_abstract_indexed_family() {
    check(
        "
       (module hom
         (def move
           (pi A (sort 0) (pi a A (pi b A (pi P (pi i A (sort 0))
             (pi e (eq A a b) (pi x (app P a) (app P b)))))))
           (lam A (sort 0) (lam a A (lam b A (lam P (pi i A (sort 0))
             (lam e (eq A a b) (lam x (app P a) (transport A a b P e x))))))))
         (theorem moveZero (eq nat zero zero)
           (app (app (app (app (app (app move nat) zero) zero)
             (lam p nat (eq nat p p))) (refl nat zero)) (refl nat zero)))
       )
    ",
    );
}

#[test]
fn declaration_admission_or_resolution_never_assumes_unchecked_values() {
    for source in [
        "(module m (def x nat x))",
        "(module m (def x nat y) (def y nat zero))",
        "(module m (def x nat y) (def y nat x))",
        "(module m (def T T nat))",
        "(module m (def x nat later) (theorem later nat zero))",
        "(module m (def f (pi x nat nat) (lam x nat (app f x))))",
        "(module m (def invalid (eq nat zero (succ zero)) (refl nat zero)) (theorem valid nat zero))",
        "(module m (theorem invalid (eq nat zero (succ zero)) (refl nat zero)))",
        "(module m (def bad (sort 0) zero) (def good nat zero))",
        "(module m (theorem hole nat ?))",
        "(module m (theorem hole nat _))",
        "(module m (def escaped nat (var 0)))",
        "(module m (def imported nat unknown))",
        "(module m (import elsewhere))",
        "(module m (def A (sort 0) (sort 0)))",
        "(module m (def value nat (succ zero)) (theorem wrong (eq nat value zero) (refl nat zero)))",
        "(module m (def x nat zero) (theorem bad (eq nat x zero) x))",
    ] {
        reject(source);
    }
}

#[test]
fn duplicate_reserved_and_invalid_identifiers_are_rejected() {
    for source in [
        "(module m (def x nat zero) (def x nat zero))",
        "(module m (def x nat zero) (theorem x nat zero))",
        "(module nat (def x nat zero))",
        "(module m (def nat nat zero))",
        "(module m (theorem transport nat zero))",
        "(module m (def zero nat zero))",
        "(module m (def var nat zero))",
        "(module m (def a (pi succ nat nat) (lam succ nat zero)))",
        "(module m (def 1x nat zero))",
        "(module m (def ñ nat zero))",
        "(module m (def x/y nat zero))",
        "(module m (def x nat zero) (theorem other nat zero)) (module x)",
        "(module m (def x nat zero) missing)",
    ] {
        reject(source);
    }
}

fn duplication_module(count: usize) -> String {
    let mut source = String::from("(module growth (def f0 (pi x nat nat) (lam x nat (succ x)))");
    for i in 1..=count {
        let p = i - 1;
        source.push_str(&format!(
            "(def f{i} (pi x nat nat) (lam x nat (app f{p} (app f{p} x))))"
        ));
    }
    source.push(')');
    source
}

#[test]
fn expansion_growth_and_depth_exhaustion_remain_inconclusive() {
    // Surface names make a compact declaration graph, but each transparent
    // occurrence expands to a distinct checked closed value. The budget must
    // count expanded size, not only input token or declaration count.
    let source = duplication_module(5);
    check(&source);
    assert!(matches!(
        check_module(
            &source,
            Limits {
                max_nodes: 200,
                ..Limits::default()
            }
        ),
        Err(KernelError::ResourceLimit(_))
    ));

    let mut deep = String::from("(module chain (def f0 (pi x nat nat) (lam x nat x))");
    for i in 1..=10 {
        let p = i - 1;
        deep.push_str(&format!(
            "(def f{i} (pi x nat nat) (lam x nat (app f{p} x)))"
        ));
    }
    deep.push(')');
    check(&deep);
    assert!(matches!(
        check_module(
            &deep,
            Limits {
                max_depth: 16,
                ..Limits::default()
            }
        ),
        Err(KernelError::ResourceLimit(_))
    ));
    assert!(matches!(
        check_module(
            "(module m (def x nat zero))",
            Limits {
                steps: 0,
                ..Limits::default()
            }
        ),
        Err(KernelError::ResourceLimit(_))
    ));
}

#[test]
fn diagnostics_locate_source_constructs_and_unchecked_declaration() {
    // All offsets are byte positions in the original input, not positions
    // inside an already-expanded term or a normalized kernel expression.
    for (source, token) in [
        (" (module m\n  (def x nat unknown))", "unknown"),
        ("\n(module m (def bad nat (assume nat)))", "assume"),
        ("(module m (def x nat (succ zero zero)))", "zero)))"),
        ("(module m (def ñ nat zero))", "ñ"),
        ("(module m (def x nat zero)) extra", "extra"),
    ] {
        let expected = source.find(token).unwrap();
        let err = check_module(source, Limits::default())
            .unwrap_err()
            .to_string();
        assert!(
            err.contains(&format!("byte {expected}:")),
            "{source}: {err}"
        );
    }
    let source =
        "(module m (def unused (eq nat zero (succ zero)) (refl nat zero)) (def correct nat zero))";
    let err = check_module(source, Limits::default())
        .unwrap_err()
        .to_string();
    assert!(
        err.contains("declaration unused") && err.contains("kernel check"),
        "{err}"
    );
}

#[test]
fn module_does_not_make_previous_check_results_global() {
    // A module is its own closed environment. Running the valid producer
    // first must not introduce an implicit cross-file import.
    check("(module producer (def evidence nat zero))");
    reject("(module consumer (theorem proof nat evidence))");

    // A binder may refer to a preceding same-named binding in its domain,
    // but no fresh binder name is in scope in its own domain.
    reject("(module m (def wrong (pi a a nat) (lam a a zero)))");
}

#[test]
fn generic_equality_examples_are_checked_as_closed_terms() {
    let checked = check(include_str!("../examples/generic_equality.rmodule"));
    assert_eq!(checked.name, "genericEquality");
    assert_eq!(checked.declarations.len(), 7);
    assert!(checked.declarations.iter().all(|d| d.theorem));
    reject(include_str!("../examples/false_classification.rmodule"));
}
