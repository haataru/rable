//! Independent closed-term examples for the auxiliary dependent kernel.
//! These use explicit de Bruijn indices and do not call the normalizer.
use rable_logic::kernel::{KernelError, Limits, Term, check_closed, infer_closed, parse_theorem};

fn v(i: u32) -> Term {
    Term::Var(i)
}
fn s(i: u32) -> Term {
    Term::Sort(i)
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
fn sigma(a: Term, b: Term) -> Term {
    Term::Sigma(Box::new(a), Box::new(b))
}
fn pair(sig: Term, a: Term, b: Term) -> Term {
    Term::Pair {
        sigma: Box::new(sig),
        first: Box::new(a),
        second: Box::new(b),
    }
}
fn fst(x: Term) -> Term {
    Term::Fst(Box::new(x))
}
fn snd(x: Term) -> Term {
    Term::Snd(Box::new(x))
}
fn succ(x: Term) -> Term {
    Term::Succ(Box::new(x))
}
fn eq(ty: Term, a: Term, b: Term) -> Term {
    Term::Eq {
        ty: Box::new(ty),
        lhs: Box::new(a),
        rhs: Box::new(b),
    }
}
fn refl(ty: Term, x: Term) -> Term {
    Term::Refl {
        ty: Box::new(ty),
        value: Box::new(x),
    }
}
fn nat_eq(a: Term, b: Term) -> Term {
    eq(Term::Nat, a, b)
}
fn nat_refl(x: Term) -> Term {
    refl(Term::Nat, x)
}
fn nat(n: usize) -> Term {
    (0..n).fold(Term::Zero, |x, _| succ(x))
}
fn elim(motive: Term, base: Term, step: Term, scrutinee: Term) -> Term {
    Term::NatElim {
        motive: Box::new(motive),
        base: Box::new(base),
        step: Box::new(step),
        scrutinee: Box::new(scrutinee),
    }
}
fn transport(ty: Term, from: Term, to: Term, motive: Term, proof: Term, value: Term) -> Term {
    Term::Transport {
        ty: Box::new(ty),
        from: Box::new(from),
        to: Box::new(to),
        motive: Box::new(motive),
        proof: Box::new(proof),
        value: Box::new(value),
    }
}
fn check(term: &Term, ty: &Term) {
    check_closed(term, ty, Limits::default())
        .unwrap_or_else(|e| panic!("term {term:?} : {ty:?}: {e}"));
}
fn reject(term: &Term, ty: &Term) {
    assert!(
        matches!(
            check_closed(term, ty, Limits::default()),
            Err(KernelError::Invalid(_))
        ),
        "should be invalid, not accepted or merely exhausted: {term:?} : {ty:?}"
    );
}
fn rejection(term: &Term) {
    assert!(
        matches!(
            infer_closed(term, Limits::default()),
            Err(KernelError::Invalid(_))
        ),
        "should be invalid: {term:?}"
    );
}

#[test]
fn universes_are_predicative_and_not_cumulative() {
    assert_eq!(infer_closed(&s(0), Limits::default()).unwrap(), s(1));
    assert_eq!(infer_closed(&s(1), Limits::default()).unwrap(), s(2));
    assert_eq!(infer_closed(&Term::Nat, Limits::default()).unwrap(), s(0));
    // A domain in Sort(1) and codomain in Sort(0) live in Sort(1).
    assert_eq!(
        infer_closed(&pi(s(0), Term::Nat), Limits::default()).unwrap(),
        s(1)
    );
    assert_eq!(
        infer_closed(&sigma(Term::Nat, s(1)), Limits::default()).unwrap(),
        s(2)
    );
    reject(&s(0), &s(0));
    reject(&Term::Nat, &s(1));
    rejection(&v(0));
    rejection(&lam(Term::Nat, v(1)));
    rejection(&pi(Term::Zero, Term::Nat));
}

#[test]
fn dependent_identity_and_composition_preserve_indexed_codomain() {
    // (A : Sort 0) -> (B : A -> Sort 0) ->
    // (f : (x:A) -> B x) -> (x : A) -> B x.
    let a = s(0);
    let b = pi(v(0), s(0));
    let f = pi(v(1), app(v(1), v(0))); // under B,A
    let x = v(2); // under f,B,A
    let ty = pi(
        a.clone(),
        pi(b.clone(), pi(f.clone(), pi(x.clone(), app(v(2), v(0))))),
    );
    let proof = lam(a, lam(b, lam(f, lam(x, app(v(1), v(0))))));
    check(&proof, &ty);

    // Independent composition: C : B -> Sort 0,
    // f : A -> B, g : (b:B) -> C b, x : A, return C(f x).
    let domains = [
        s(0),
        s(0),
        pi(v(0), s(0)),
        pi(v(2), v(2)),
        pi(v(2), app(v(2), v(0))),
        v(4),
    ];
    let ty = domains
        .iter()
        .cloned()
        .rev()
        .fold(app(v(3), app(v(2), v(0))), |body, d| pi(d, body));
    let proof = domains
        .iter()
        .cloned()
        .rev()
        .fold(app(v(1), app(v(2), v(0))), |body, d| lam(d, body));
    check(&proof, &ty);

    // Instantiation beta normalizes the type family after substitution.
    let specialized = app(
        lam(pi(Term::Nat, s(0)), lam(Term::Nat, app(v(1), v(0)))),
        lam(Term::Nat, Term::Nat),
    );
    check(&app(specialized, nat(2)), &s(0));
}

#[test]
fn sigma_projection_and_indexed_reflexivity() {
    // p : Σ n : Nat, n = n, so snd(p) has type fst(p) = fst(p).
    let sig = sigma(Term::Nat, nat_eq(v(0), v(0)));
    let projection_ty = pi(sig.clone(), nat_eq(fst(v(0)), fst(v(0))));
    check(&lam(sig.clone(), snd(v(0))), &projection_ty);
    check(&lam(sig.clone(), nat_refl(fst(v(0)))), &projection_ty);

    let one = nat(1);
    let packed = pair(sig.clone(), one.clone(), nat_refl(one.clone()));
    check(&packed, &sig);
    check(&snd(packed.clone()), &nat_eq(one.clone(), one.clone()));
    check(&nat_refl(fst(packed)), &nat_eq(one.clone(), one.clone()));
    rejection(&snd(Term::Zero));
    rejection(&pair(sig, one, nat_refl(Term::Zero)));
}

#[test]
fn induction_checks_dependent_motive_and_compute_rule() {
    // P n := n = n. Step ignores its induction hypothesis but each binder
    // remains dependent on n, including the result at n+1.
    let motive = lam(Term::Nat, nat_eq(v(0), v(0)));
    let step = lam(Term::Nat, lam(nat_eq(v(0), v(0)), nat_refl(succ(v(1)))));
    let ind = lam(
        Term::Nat,
        elim(motive.clone(), nat_refl(Term::Zero), step.clone(), v(0)),
    );
    check(&ind, &pi(Term::Nat, nat_eq(v(0), v(0))));
    rejection(&elim(
        motive.clone(),
        nat_refl(nat(1)),
        step.clone(),
        Term::Zero,
    ));
    let bad_step = lam(Term::Nat, lam(nat_eq(v(0), v(0)), nat_refl(v(1))));
    rejection(&elim(
        motive.clone(),
        nat_refl(Term::Zero),
        bad_step,
        nat(1),
    ));
    rejection(&elim(
        lam(Term::Nat, Term::Zero),
        Term::Zero,
        step.clone(),
        Term::Zero,
    ));
    rejection(&elim(motive, nat_refl(Term::Zero), step, s(0)));

    // Constant Nat motive and step succ(ih) compute the scrutinee.
    let count = elim(
        lam(Term::Nat, Term::Nat),
        Term::Zero,
        lam(Term::Nat, lam(Term::Nat, succ(v(0)))),
        nat(3),
    );
    check(&count, &Term::Nat);
    check(&nat_refl(nat(3)), &nat_eq(count, nat(3)));
}

#[test]
fn transport_checks_equality_and_target_family() {
    // ∀ a b : Nat, a=b -> a=a -> b=b. Under the last binder:
    // pa=0, equality=1, b=2, a=3.
    let motive = lam(Term::Nat, nat_eq(v(0), v(0)));
    let proof = lam(
        Term::Nat,
        lam(
            Term::Nat,
            lam(
                nat_eq(v(1), v(0)),
                lam(
                    nat_eq(v(2), v(2)),
                    transport(Term::Nat, v(3), v(2), motive.clone(), v(1), v(0)),
                ),
            ),
        ),
    );
    let ty = pi(
        Term::Nat,
        pi(
            Term::Nat,
            pi(
                nat_eq(v(1), v(0)),
                pi(nat_eq(v(2), v(2)), nat_eq(v(2), v(2))),
            ),
        ),
    );
    check(&proof, &ty);
    let n = nat(2);
    let value = nat_refl(n.clone());
    let good = transport(
        Term::Nat,
        n.clone(),
        n.clone(),
        motive.clone(),
        value.clone(),
        value.clone(),
    );
    check(&good, &nat_eq(n.clone(), n.clone()));
    // Transport along reflexivity reduces to the original evidence.
    check(
        &refl(nat_eq(n.clone(), n.clone()), value.clone()),
        &eq(nat_eq(n.clone(), n.clone()), good, value.clone()),
    );
    rejection(&transport(
        Term::Nat,
        n.clone(),
        nat(1),
        motive.clone(),
        value.clone(),
        value.clone(),
    ));
    rejection(&transport(
        Term::Nat,
        n.clone(),
        n.clone(),
        lam(s(0), Term::Nat),
        value.clone(),
        value.clone(),
    ));
    rejection(&transport(
        Term::Nat,
        n.clone(),
        n,
        motive,
        value,
        nat_refl(Term::Zero),
    ));
}

#[test]
fn beta_and_context_lookup_are_capture_avoiding() {
    // Under y : Nat, (λ x : Nat. λ z : Nat. x) y reduces to
    // λ z : Nat. y, not λ z : Nat. z.
    let redex = app(lam(Term::Nat, lam(Term::Nat, v(1))), v(0));
    let constant = lam(Term::Nat, v(1));
    let identity = lam(Term::Nat, v(0));
    let fun_ty = pi(Term::Nat, Term::Nat);
    let proof = lam(Term::Nat, refl(fun_ty.clone(), constant.clone()));
    check(
        &proof,
        &pi(Term::Nat, eq(fun_ty.clone(), redex.clone(), constant)),
    );
    reject(&proof, &pi(Term::Nat, eq(fun_ty, redex, identity)));

    // Lookup of an older dependent variable must shift its stored type across
    // both binders: p : Eq Nat n n retains n after binding a newer k.
    let proof = lam(Term::Nat, lam(nat_eq(v(0), v(0)), lam(Term::Nat, v(1))));
    check(
        &proof,
        &pi(
            Term::Nat,
            pi(nat_eq(v(0), v(0)), pi(Term::Nat, nat_eq(v(2), v(2)))),
        ),
    );
    reject(
        &proof,
        &pi(
            Term::Nat,
            pi(nat_eq(v(0), v(0)), pi(Term::Nat, nat_eq(v(0), v(0)))),
        ),
    );
}

#[test]
fn malformed_equality_and_terms_do_not_admit() {
    rejection(&eq(Term::Nat, Term::Zero, s(0)));
    rejection(&eq(Term::Zero, Term::Zero, Term::Zero));
    rejection(&refl(Term::Nat, s(0)));
    reject(&nat_refl(Term::Zero), &nat_eq(Term::Zero, nat(1)));
    rejection(&app(Term::Zero, Term::Zero));
    rejection(&app(lam(Term::Nat, Term::Zero), s(0)));
}

#[test]
fn budgets_fail_closed() {
    for limits in [
        Limits {
            steps: 0,
            ..Limits::default()
        },
        Limits {
            max_depth: 1,
            ..Limits::default()
        },
        Limits {
            max_nodes: 1,
            ..Limits::default()
        },
    ] {
        let term = lam(Term::Nat, succ(v(0)));
        assert!(matches!(
            check_closed(&term, &pi(Term::Nat, Term::Nat), limits),
            Err(KernelError::ResourceLimit(_))
        ));
    }
    assert!(
        infer_closed(
            &s(4),
            Limits {
                max_universe: 2,
                ..Limits::default()
            }
        )
        .is_err()
    );
    assert!(matches!(
        infer_closed(
            &Term::Nat,
            Limits {
                max_depth: 257,
                ..Limits::default()
            }
        ),
        Err(KernelError::ResourceLimit(_))
    ));
}

#[test]
fn theorem_parser_is_exact_and_checker_does_not_assume_names() {
    let source = "(theorem self (pi nat (eq nat (var 0) (var 0))) (lam nat (refl nat (var 0))))";
    let t = parse_theorem(source, Limits::default()).unwrap();
    assert_eq!(t.name, "self");
    assert_eq!(t.ty, pi(Term::Nat, nat_eq(v(0), v(0))));
    assert_eq!(t.proof, lam(Term::Nat, nat_refl(v(0))));
    check(&t.proof, &t.ty);
    for source in [
        "(theorem x nat zero) (theorem y nat zero)",
        "(theorem x nat (assume nat))",
        "(theorem x nat (var -1))",
        "(theorem x nat (sort 4294967296))",
        "(theorem x nat (succ zero zero))",
        "(theorem x nat zero",
    ] {
        assert!(
            parse_theorem(source, Limits::default()).is_err(),
            "{source}"
        );
    }
}

fn add_right(a: Term, b: Term) -> Term {
    elim(
        lam(Term::Nat, Term::Nat),
        a,
        lam(Term::Nat, lam(Term::Nat, succ(v(0)))),
        b,
    )
}

#[test]
fn induction_with_neutral_recursion_and_transport_congruence() {
    // Independently corresponds to Lean's addLeftZero theorem:
    // ∀ n : Nat, addRight(0,n) = n. The step uses transport along
    // the induction hypothesis, not a proof of the result by assumption.
    let p = lam(Term::Nat, nat_eq(add_right(Term::Zero, v(0)), v(0)));
    let step = lam(
        Term::Nat,
        lam(
            nat_eq(add_right(Term::Zero, v(0)), v(0)),
            transport(
                Term::Nat,
                add_right(Term::Zero, v(1)),
                v(1),
                lam(
                    Term::Nat,
                    nat_eq(succ(add_right(Term::Zero, v(2))), succ(v(0))),
                ),
                v(0),
                nat_refl(succ(add_right(Term::Zero, v(1)))),
            ),
        ),
    );
    let proof = lam(Term::Nat, elim(p, nat_refl(Term::Zero), step, v(0)));
    check(
        &proof,
        &pi(Term::Nat, nat_eq(add_right(Term::Zero, v(0)), v(0))),
    );

    // An open motive captures an outer variable independently of the
    // induction index: ∀ a : Nat, a=a.
    let p = lam(Term::Nat, nat_eq(v(1), v(1)));
    let step = lam(Term::Nat, lam(nat_eq(v(1), v(1)), v(0)));
    let proof = lam(Term::Nat, elim(p, nat_refl(v(0)), step, nat(2)));
    check(&proof, &pi(Term::Nat, nat_eq(v(0), v(0))));
}

#[test]
fn fully_dependent_transport_and_indexed_reflexivity() {
    // ∀ (A : Sort 0)(a b:A)(P:A→Sort 0)(e:a=b)(x:P a), P b.
    // These domains are each relative to their own preceding context.
    let domains = [
        s(0),
        v(0),
        v(1),
        pi(v(2), s(0)),
        eq(v(3), v(2), v(1)),
        app(v(1), v(3)),
    ];
    let ty = domains
        .iter()
        .cloned()
        .rev()
        .fold(app(v(2), v(3)), |body, d| pi(d, body));
    let proof = domains
        .iter()
        .cloned()
        .rev()
        .fold(transport(v(5), v(4), v(3), v(2), v(1), v(0)), |body, d| {
            lam(d, body)
        });
    check(&proof, &ty);

    // ∀ (A : Sort 0)(B:A→Sort 0)(a:A)(b:B a), b=b.
    let domains = [s(0), pi(v(0), s(0)), v(1), app(v(1), v(0))];
    let evidence = refl(app(v(2), v(1)), v(0));
    let proof = domains
        .iter()
        .cloned()
        .rev()
        .fold(evidence, |body, d| lam(d, body));
    let ty = domains
        .iter()
        .cloned()
        .rev()
        .fold(eq(app(v(2), v(1)), v(0), v(0)), |body, d| pi(d, body));
    check(&proof, &ty);
}
