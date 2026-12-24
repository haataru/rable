//! Syntax-directed inference in the explicit dependent calculus.
//!
//! The context is ordered oldest to newest. A declaration's type lives in the
//! prefix that preceded its binder, not in the current context. Conversion is
//! permitted only after type checking both sides through these inference rules.
use super::normalize::{instantiate, normalize, shift, validate_shape};
use super::{Budget, KResult, KernelError, Limits, Term};

fn invalid<T>(msg: &str) -> KResult<T> {
    Err(KernelError::Invalid(msg.to_owned()))
}
fn resource<T>(msg: &str) -> KResult<T> {
    Err(KernelError::ResourceLimit(msg.to_owned()))
}
fn app(f: Term, x: Term) -> Term {
    Term::App(Box::new(f), Box::new(x))
}
fn pi(a: Term, b: Term) -> Term {
    Term::Pi(Box::new(a), Box::new(b))
}
fn eq(ty: Term, lhs: Term, rhs: Term) -> Term {
    Term::Eq {
        ty: Box::new(ty),
        lhs: Box::new(lhs),
        rhs: Box::new(rhs),
    }
}

/// Infer from an empty context, with one shared budget.
pub fn infer_closed(term: &Term, limits: Limits) -> KResult<Term> {
    let mut budget = Budget::new(limits)?;
    validate_shape(term, &mut budget)?;
    let mut checker = Checker {
        ctx: vec![],
        budget,
    };
    checker.infer(term, 0)
}

/// Check a closed term against a closed, well-formed type. Neither term nor
/// expected type can introduce declarations into the empty context.
pub fn check_closed(term: &Term, expected: &Term, limits: Limits) -> KResult<()> {
    let mut budget = Budget::new(limits)?;
    validate_shape(term, &mut budget)?;
    validate_shape(expected, &mut budget)?;
    let mut checker = Checker {
        ctx: vec![],
        budget,
    };
    checker.universe(expected, 0)?;
    checker.check(term, expected, 0)
}

struct Checker {
    ctx: Vec<Term>,
    budget: Budget,
}
impl Checker {
    fn with_binder<T>(
        &mut self,
        ty: &Term,
        body: impl FnOnce(&mut Self) -> KResult<T>,
    ) -> KResult<T> {
        if self.ctx.len() >= self.budget.limits.max_depth {
            return resource("context depth");
        }
        self.ctx.push(ty.clone());
        let res = body(self);
        self.ctx.pop();
        res
    }
    fn conversion(&mut self, left: &Term, right: &Term, depth: usize) -> KResult<()> {
        self.budget.tick(depth)?;
        // Both types have already been established by the typing premises.
        // No reduction, equality or fast-path equality exempts those premises.
        let a = normalize(left, &mut self.budget)?;
        let b = normalize(right, &mut self.budget)?;
        if a == b {
            Ok(())
        } else {
            invalid("type mismatch (not definitionally equal)")
        }
    }
    /// Internal check at known well-formed expected type.
    fn check(&mut self, term: &Term, expected: &Term, depth: usize) -> KResult<()> {
        self.budget.tick(depth)?;
        let actual = self.infer(term, depth + 1)?;
        self.conversion(&actual, expected, depth + 1)
    }
    fn universe(&mut self, term: &Term, depth: usize) -> KResult<u32> {
        self.budget.tick(depth)?;
        let ty = self.infer(term, depth + 1)?;
        match normalize(&ty, &mut self.budget)? {
            Term::Sort(i) => self.level(i),
            _ => invalid("expected a well-formed type inhabiting a universe"),
        }
    }
    fn level(&self, i: u32) -> KResult<u32> {
        if i > self.budget.limits.max_universe {
            resource("universe limit")
        } else {
            Ok(i)
        }
    }
    fn family(&mut self, f: &Term, domain: &Term, depth: usize) -> KResult<u32> {
        // Homogeneous type families only: f : (x:domain) -> Sort(i).
        // In the normalized function type, the codomain is in a context
        // extended by x; closed Sort(i) has no dependency on that variable.
        self.budget.tick(depth)?;
        let fty = self.infer(f, depth + 1)?;
        match normalize(&fty, &mut self.budget)? {
            Term::Pi(a, b) => {
                self.conversion(&a, domain, depth + 1)?;
                match *b {
                    Term::Sort(i) => self.level(i),
                    _ => invalid("family codomain must be a universe"),
                }
            }
            _ => invalid("motive must be a dependent function into a universe"),
        }
    }
    fn infer(&mut self, e: &Term, depth: usize) -> KResult<Term> {
        self.budget.tick(depth)?;
        let d = depth + 1;
        let ty = match e {
            Term::Var(k) => {
                let distance = usize::try_from(*k)
                    .ok()
                    .and_then(|k| k.checked_add(1))
                    .ok_or_else(|| KernelError::Invalid("unbound de Bruijn variable".into()))?;
                let prefix = self
                    .ctx
                    .len()
                    .checked_sub(distance)
                    .ok_or_else(|| KernelError::Invalid("unbound de Bruijn variable".into()))?;
                let shift_by = i32::try_from(distance)
                    .map_err(|_| KernelError::ResourceLimit("context shift".into()))?;
                shift(&self.ctx[prefix], shift_by, 0, &mut self.budget)?
            }
            Term::Sort(i) => {
                self.level(*i)?;
                let next = i
                    .checked_add(1)
                    .ok_or_else(|| KernelError::ResourceLimit("universe successor".into()))?;
                Term::Sort(self.level(next)?)
            }
            Term::Pi(a, b) | Term::Sigma(a, b) => {
                let ua = self.universe(a, d)?;
                let ub = self.with_binder(a, |c| c.universe(b, d))?;
                Term::Sort(self.level(ua.max(ub))?)
            }
            Term::Lam(a, b) => {
                self.universe(a, d)?;
                let body_ty = self.with_binder(a, |c| c.infer(b, d))?;
                // Inference gives body_ty in the extended context, exactly
                // the scope in which the codomain of Pi must be represented.
                pi((**a).clone(), body_ty)
            }
            Term::App(f, x) => {
                let fty = self.infer(f, d)?;
                match normalize(&fty, &mut self.budget)? {
                    Term::Pi(a, b) => {
                        self.check(x, &a, d)?;
                        instantiate(&b, x, &mut self.budget)?
                    }
                    _ => return invalid("application of a non-function"),
                }
            }
            Term::Pair {
                sigma,
                first,
                second,
            } => {
                self.universe(sigma, d)?;
                match normalize(sigma, &mut self.budget)? {
                    Term::Sigma(a, b) => {
                        self.check(first, &a, d)?;
                        let second_ty = instantiate(&b, first, &mut self.budget)?;
                        self.check(second, &second_ty, d)?;
                        (**sigma).clone()
                    }
                    _ => return invalid("pair annotation is not a Sigma type"),
                }
            }
            Term::Fst(p) => {
                let pty = self.infer(p, d)?;
                match normalize(&pty, &mut self.budget)? {
                    Term::Sigma(a, _) => *a,
                    _ => return invalid("first projection requires a Sigma pair"),
                }
            }
            Term::Snd(p) => {
                let pty = self.infer(p, d)?;
                match normalize(&pty, &mut self.budget)? {
                    Term::Sigma(_, b) => instantiate(&b, &Term::Fst(p.clone()), &mut self.budget)?,
                    _ => return invalid("second projection requires a Sigma pair"),
                }
            }
            Term::Nat => Term::Sort(self.level(0)?),
            Term::Zero => Term::Nat,
            Term::Succ(n) => {
                self.check(n, &Term::Nat, d)?;
                Term::Nat
            }
            Term::NatElim {
                motive,
                base,
                step,
                scrutinee,
            } => {
                self.family(motive, &Term::Nat, d)?;
                let base_ty = app((**motive).clone(), Term::Zero);
                self.check(base, &base_ty, d)?;
                // Under n binding: P n. Under n, ih binding: P (succ n).
                let p_under_n = shift(motive, 1, 0, &mut self.budget)?;
                let p_under_ih = shift(motive, 2, 0, &mut self.budget)?;
                let ih = app(p_under_n, Term::Var(0));
                let successor = app(p_under_ih, Term::Succ(Box::new(Term::Var(1))));
                let step_ty = pi(Term::Nat, pi(ih, successor));
                validate_shape(&step_ty, &mut self.budget)?;
                self.check(step, &step_ty, d)?;
                self.check(scrutinee, &Term::Nat, d)?;
                app((**motive).clone(), (**scrutinee).clone())
            }
            Term::Bool | Term::Unit | Term::Empty => Term::Sort(self.level(0)?),
            Term::False | Term::True => Term::Bool,
            Term::Star => Term::Unit,
            Term::BoolElim {
                motive,
                false_case,
                true_case,
                scrutinee,
            } => {
                // No erased branch can bypass typing, even when scrutinee
                // is a known constructor. Motive domain is exactly Bool.
                self.family(motive, &Term::Bool, d)?;
                self.check(false_case, &app((**motive).clone(), Term::False), d)?;
                self.check(true_case, &app((**motive).clone(), Term::True), d)?;
                self.check(scrutinee, &Term::Bool, d)?;
                app((**motive).clone(), (**scrutinee).clone())
            }
            Term::UnitElim {
                motive,
                star_case,
                scrutinee,
            } => {
                self.family(motive, &Term::Unit, d)?;
                self.check(star_case, &app((**motive).clone(), Term::Star), d)?;
                self.check(scrutinee, &Term::Unit, d)?;
                app((**motive).clone(), (**scrutinee).clone())
            }
            Term::EmptyElim { motive, scrutinee } => {
                // Empty has no introduction rule. Elimination is possible
                // only with a real typed inhabitant in the context.
                self.family(motive, &Term::Empty, d)?;
                self.check(scrutinee, &Term::Empty, d)?;
                app((**motive).clone(), (**scrutinee).clone())
            }
            Term::Eq { ty, lhs, rhs } => {
                let level = self.universe(ty, d)?;
                self.check(lhs, ty, d)?;
                self.check(rhs, ty, d)?;
                Term::Sort(level)
            }
            Term::Refl { ty, value } => {
                self.universe(ty, d)?;
                self.check(value, ty, d)?;
                eq((**ty).clone(), (**value).clone(), (**value).clone())
            }
            Term::Transport {
                ty,
                from,
                to,
                motive,
                proof,
                value,
            } => {
                self.universe(ty, d)?;
                self.check(from, ty, d)?;
                self.check(to, ty, d)?;
                self.family(motive, ty, d)?;
                let equality = eq((**ty).clone(), (**from).clone(), (**to).clone());
                validate_shape(&equality, &mut self.budget)?;
                self.check(proof, &equality, d)?;
                let before = app((**motive).clone(), (**from).clone());
                self.check(value, &before, d)?;
                app((**motive).clone(), (**to).clone())
            }
        };
        // Generated types may be larger than their source expression (e.g.
        // substitution or duplicated equality operands). Never hand a type
        // outside the agreed shape budget back to a later conversion.
        validate_shape(&ty, &mut self.budget)?;
        Ok(ty)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn b(t: Term) -> Box<Term> {
        Box::new(t)
    }
    #[test]
    fn context_lookup_shifts_past_binders() {
        // λ A : Sort0. λ x:A. λ y:A. x
        let t = Term::Lam(
            b(Term::Sort(0)),
            b(Term::Lam(
                b(Term::Var(0)),
                b(Term::Lam(b(Term::Var(1)), b(Term::Var(1)))),
            )),
        );
        let expected = pi(
            Term::Sort(0),
            pi(Term::Var(0), pi(Term::Var(1), Term::Var(2))),
        );
        assert_eq!(infer_closed(&t, Limits::default()).unwrap(), expected);
        check_closed(&t, &expected, Limits::default()).unwrap();
    }
    #[test]
    fn unbound_terms_do_not_pass_reflexive_conversion() {
        let t = Term::Var(0);
        assert!(check_closed(&t, &t, Limits::default()).is_err());
    }
    #[test]
    fn bad_application_cannot_reduce_away_ill_typed_argument() {
        // (λ _:Nat. Nat) applied to a universe rather than a Nat term.
        let bad_ty = app(Term::Lam(b(Term::Nat), b(Term::Nat)), Term::Sort(0));
        assert!(check_closed(&Term::Zero, &bad_ty, Limits::default()).is_err());
    }
    #[test]
    fn no_cumulative_universe_coercion() {
        assert!(check_closed(&Term::Nat, &Term::Sort(1), Limits::default()).is_err());
        check_closed(&Term::Nat, &Term::Sort(0), Limits::default()).unwrap();
    }
    fn refl(t: Term) -> Term {
        Term::Refl {
            ty: b(Term::Nat),
            value: b(t),
        }
    }
    fn nat_eq(x: Term, y: Term) -> Term {
        eq(Term::Nat, x, y)
    }
    fn lam(a: Term, x: Term) -> Term {
        Term::Lam(b(a), b(x))
    }
    fn succ(x: Term) -> Term {
        Term::Succ(b(x))
    }
    #[test]
    fn sigma_second_component_uses_actual_first_component() {
        let sigma = Term::Sigma(b(Term::Nat), b(nat_eq(Term::Var(0), Term::Var(0))));
        let one = succ(Term::Zero);
        let pair = Term::Pair {
            sigma: b(sigma.clone()),
            first: b(one.clone()),
            second: b(refl(one.clone())),
        };
        let snd = Term::Snd(b(pair));
        check_closed(&snd, &nat_eq(one.clone(), one.clone()), Limits::default()).unwrap();
        let bad = Term::Pair {
            sigma: b(sigma),
            first: b(one),
            second: b(refl(Term::Zero)),
        };
        assert!(infer_closed(&bad, Limits::default()).is_err());
    }
    #[test]
    fn nat_elim_dependent_predicate_and_step() {
        let motive = lam(Term::Nat, nat_eq(Term::Var(0), Term::Var(0)));
        let step = lam(
            Term::Nat,
            lam(nat_eq(Term::Var(0), Term::Var(0)), refl(succ(Term::Var(1)))),
        );
        let n = succ(succ(Term::Zero));
        let p = Term::NatElim {
            motive: b(motive.clone()),
            base: b(refl(Term::Zero)),
            step: b(step.clone()),
            scrutinee: b(n.clone()),
        };
        check_closed(&p, &nat_eq(n.clone(), n), Limits::default()).unwrap();
        let bad_step = lam(
            Term::Nat,
            lam(nat_eq(Term::Var(0), Term::Var(0)), Term::Var(0)),
        );
        let bad = Term::NatElim {
            motive: b(motive.clone()),
            base: b(refl(Term::Zero)),
            step: b(bad_step),
            scrutinee: b(Term::Zero),
        };
        // A bad step is invalid even at zero where reduction discards it.
        assert!(infer_closed(&bad, Limits::default()).is_err());
        let bad = Term::NatElim {
            motive: b(motive),
            base: b(refl(Term::Zero)),
            step: b(step),
            scrutinee: b(Term::Sort(0)),
        };
        assert!(infer_closed(&bad, Limits::default()).is_err());
    }
    #[test]
    fn nat_elim_shifts_a_motive_capturing_ambient_binder() {
        // λ a:Nat. induction proving a=a for every n, with the motive
        // capturing a and the step introducing both n and ih.
        let motive = lam(Term::Nat, nat_eq(Term::Var(1), Term::Var(1)));
        let step = lam(
            Term::Nat,
            lam(nat_eq(Term::Var(1), Term::Var(1)), refl(Term::Var(2))),
        );
        let body = Term::NatElim {
            motive: b(motive),
            base: b(refl(Term::Var(0))),
            step: b(step),
            scrutinee: b(succ(succ(Term::Zero))),
        };
        let proof = lam(Term::Nat, body);
        check_closed(
            &proof,
            &pi(Term::Nat, nat_eq(Term::Var(0), Term::Var(0))),
            Limits::default(),
        )
        .unwrap();
    }
    #[test]
    fn transport_requires_the_exact_equality_and_family_value() {
        let one = succ(Term::Zero);
        let family = lam(Term::Nat, nat_eq(Term::Var(0), Term::Var(0)));
        let good = Term::Transport {
            ty: b(Term::Nat),
            from: b(one.clone()),
            to: b(one.clone()),
            motive: b(family.clone()),
            proof: b(refl(one.clone())),
            value: b(refl(one.clone())),
        };
        check_closed(&good, &nat_eq(one.clone(), one.clone()), Limits::default()).unwrap();
        let bad = Term::Transport {
            ty: b(Term::Nat),
            from: b(Term::Zero),
            to: b(one),
            motive: b(family),
            proof: b(refl(Term::Zero)),
            value: b(refl(Term::Zero)),
        };
        assert!(infer_closed(&bad, Limits::default()).is_err());
    }
    #[test]
    fn transport_works_over_unknown_equality_proof_in_context() {
        // λ a:Nat. λ b:Nat. λ e:Eq Nat a b. transport (λ n.Eq Nat a n) e (refl a).
        let mot = lam(Term::Nat, nat_eq(Term::Var(3), Term::Var(0)));
        let transport = Term::Transport {
            ty: b(Term::Nat),
            from: b(Term::Var(2)),
            to: b(Term::Var(1)),
            motive: b(mot),
            proof: b(Term::Var(0)),
            value: b(refl(Term::Var(2))),
        };
        let proof = lam(
            Term::Nat,
            lam(
                Term::Nat,
                lam(nat_eq(Term::Var(1), Term::Var(0)), transport),
            ),
        );
        let ty = pi(
            Term::Nat,
            pi(
                Term::Nat,
                pi(
                    nat_eq(Term::Var(1), Term::Var(0)),
                    nat_eq(Term::Var(2), Term::Var(1)),
                ),
            ),
        );
        check_closed(&proof, &ty, Limits::default()).unwrap();
    }
    #[test]
    fn public_entry_checks_manual_shape_and_index_even_without_parser() {
        let limits = Limits {
            max_depth: 8,
            ..Limits::default()
        };
        let deep = (0..12).fold(Term::Zero, |t, _| succ(t));
        assert!(matches!(
            infer_closed(&deep, limits),
            Err(KernelError::ResourceLimit(_))
        ));
        let limits = Limits {
            max_universe: 1,
            ..Limits::default()
        };
        assert!(matches!(
            infer_closed(&Term::Sort(1), limits),
            Err(KernelError::ResourceLimit(_))
        ));
        assert!(matches!(
            infer_closed(&Term::Var(u32::MAX), Limits::default()),
            Err(KernelError::Invalid(_))
        ));
        let limits = Limits {
            max_nodes: 2,
            ..Limits::default()
        };
        assert!(matches!(
            check_closed(&Term::Zero, &pi(Term::Nat, Term::Nat), limits),
            Err(KernelError::ResourceLimit(_))
        ));
    }
}
