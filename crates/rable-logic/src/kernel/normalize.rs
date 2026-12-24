//! Capture-avoiding operations on explicitly bound de Bruijn syntax.
//! These are internal operations on typed terms; they do not prove typing.
use super::{Budget, KResult, KernelError, Term};

fn invalid(message: &str) -> KernelError {
    KernelError::Invalid(message.into())
}
fn resource(message: &str) -> KernelError {
    KernelError::ResourceLimit(message.into())
}

fn visit(term: &Term, depth: usize, count: &mut usize, budget: &mut Budget) -> KResult<()> {
    budget.tick(depth)?;
    *count = count
        .checked_add(1)
        .ok_or_else(|| resource("term node count"))?;
    if *count > budget.limits.max_nodes {
        return Err(resource("term node count"));
    }
    if let Term::Sort(i) = term
        && *i > budget.limits.max_universe
    {
        return Err(resource("universe level"));
    }
    children(term, |child, _binder| {
        visit(child, depth + 1, count, budget)
    })
}

/// Walk immediate children in declaration order. Only Pi/Sigma codomains and
/// Lam bodies introduce a binder; motives and steps of eliminators are
/// explicit function terms, not implicit binder scopes.
fn children(term: &Term, mut f: impl FnMut(&Term, bool) -> KResult<()>) -> KResult<()> {
    use Term::*;
    match term {
        Var(_) | Sort(_) | Nat | Zero | Bool | False | True | Unit | Star | Empty => {}
        Pi(a, b) | Lam(a, b) | Sigma(a, b) => {
            f(a, false)?;
            f(b, true)?;
        }
        App(a, b) => {
            f(a, false)?;
            f(b, false)?;
        }
        Fst(t) | Snd(t) | Succ(t) => f(t, false)?,
        Pair {
            sigma,
            first,
            second,
        } => {
            f(sigma, false)?;
            f(first, false)?;
            f(second, false)?;
        }
        NatElim {
            motive,
            base,
            step,
            scrutinee,
        } => {
            f(motive, false)?;
            f(base, false)?;
            f(step, false)?;
            f(scrutinee, false)?;
        }
        BoolElim {
            motive,
            false_case,
            true_case,
            scrutinee,
        } => {
            f(motive, false)?;
            f(false_case, false)?;
            f(true_case, false)?;
            f(scrutinee, false)?;
        }
        UnitElim {
            motive,
            star_case,
            scrutinee,
        } => {
            f(motive, false)?;
            f(star_case, false)?;
            f(scrutinee, false)?;
        }
        EmptyElim { motive, scrutinee } => {
            f(motive, false)?;
            f(scrutinee, false)?;
        }
        Eq { ty, lhs, rhs } => {
            f(ty, false)?;
            f(lhs, false)?;
            f(rhs, false)?;
        }
        Refl { ty, value } => {
            f(ty, false)?;
            f(value, false)?;
        }
        Transport {
            ty,
            from,
            to,
            motive,
            proof,
            value,
        } => {
            f(ty, false)?;
            f(from, false)?;
            f(to, false)?;
            f(motive, false)?;
            f(proof, false)?;
            f(value, false)?;
        }
    }
    Ok(())
}

pub(crate) fn validate_shape(term: &Term, budget: &mut Budget) -> KResult<()> {
    visit(term, 0, &mut 0, budget)
}

/// Rebuild a term from transformed children. All child results have already
/// been traversed by the caller, including accounting for any substitution.
fn rebuild(term: &Term, mut f: impl FnMut(&Term, bool) -> KResult<Term>) -> KResult<Term> {
    use Term::*;
    let mut go = |t: &Term, binder| f(t, binder).map(Box::new);
    Ok(match term {
        Var(n) => Var(*n),
        Sort(n) => Sort(*n),
        Nat => Nat,
        Zero => Zero,
        Bool => Bool,
        False => False,
        True => True,
        Unit => Unit,
        Star => Star,
        Empty => Empty,
        Pi(a, b) => Pi(go(a, false)?, go(b, true)?),
        Lam(a, b) => Lam(go(a, false)?, go(b, true)?),
        Sigma(a, b) => Sigma(go(a, false)?, go(b, true)?),
        App(a, b) => App(go(a, false)?, go(b, false)?),
        Fst(t) => Fst(go(t, false)?),
        Snd(t) => Snd(go(t, false)?),
        Succ(t) => Succ(go(t, false)?),
        Pair {
            sigma,
            first,
            second,
        } => Pair {
            sigma: go(sigma, false)?,
            first: go(first, false)?,
            second: go(second, false)?,
        },
        NatElim {
            motive,
            base,
            step,
            scrutinee,
        } => NatElim {
            motive: go(motive, false)?,
            base: go(base, false)?,
            step: go(step, false)?,
            scrutinee: go(scrutinee, false)?,
        },
        BoolElim {
            motive,
            false_case,
            true_case,
            scrutinee,
        } => BoolElim {
            motive: go(motive, false)?,
            false_case: go(false_case, false)?,
            true_case: go(true_case, false)?,
            scrutinee: go(scrutinee, false)?,
        },
        UnitElim {
            motive,
            star_case,
            scrutinee,
        } => UnitElim {
            motive: go(motive, false)?,
            star_case: go(star_case, false)?,
            scrutinee: go(scrutinee, false)?,
        },
        EmptyElim { motive, scrutinee } => EmptyElim {
            motive: go(motive, false)?,
            scrutinee: go(scrutinee, false)?,
        },
        Eq { ty, lhs, rhs } => Eq {
            ty: go(ty, false)?,
            lhs: go(lhs, false)?,
            rhs: go(rhs, false)?,
        },
        Refl { ty, value } => Refl {
            ty: go(ty, false)?,
            value: go(value, false)?,
        },
        Transport {
            ty,
            from,
            to,
            motive,
            proof,
            value,
        } => Transport {
            ty: go(ty, false)?,
            from: go(from, false)?,
            to: go(to, false)?,
            motive: go(motive, false)?,
            proof: go(proof, false)?,
            value: go(value, false)?,
        },
    })
}
#[derive(Clone, Copy)]
enum Rewrite<'a> {
    Shift { delta: i64, cutoff: u32 },
    Instantiate { arg: &'a Term, level: u32 },
}
impl Rewrite<'_> {
    fn under(self) -> KResult<Self> {
        let add = |n: u32| {
            n.checked_add(1)
                .ok_or_else(|| invalid("de Bruijn binder index overflow"))
        };
        Ok(match self {
            Self::Shift { delta, cutoff } => Self::Shift {
                delta,
                cutoff: add(cutoff)?,
            },
            Self::Instantiate { arg, level } => Self::Instantiate {
                arg,
                level: add(level)?,
            },
        })
    }
}

/// A single traversal builds a bounded tree; counts for duplicated arguments
/// are charged to the same output counter, not to independent copy budgets.
fn rewrite(
    term: &Term,
    op: Rewrite<'_>,
    depth: usize,
    count: &mut usize,
    budget: &mut Budget,
) -> KResult<Term> {
    if let (Term::Var(n), Rewrite::Instantiate { arg, level }) = (term, op)
        && *n == level
    {
        budget.tick(depth)?;
        // A variable at the eliminated binder is replaced by a copy of the
        // argument lifted past each intervening binder. The argument's own
        // locally bound indices remain untouched.
        return rewrite(
            arg,
            Rewrite::Shift {
                delta: i64::from(level),
                cutoff: 0,
            },
            depth,
            count,
            budget,
        );
    }
    budget.tick(depth)?;
    *count = count
        .checked_add(1)
        .ok_or_else(|| resource("term node count"))?;
    if *count > budget.limits.max_nodes {
        return Err(resource("term node count"));
    }
    if let Term::Var(n) = term {
        let shifted = match op {
            Rewrite::Shift { delta, cutoff } if *n >= cutoff => {
                let new = i64::from(*n)
                    .checked_add(delta)
                    .and_then(|n| u32::try_from(n).ok())
                    .ok_or_else(|| invalid("de Bruijn shift outside index range"))?;
                if new < cutoff {
                    return Err(invalid("de Bruijn shift crosses binder cutoff"));
                }
                new
            }
            Rewrite::Instantiate { level, .. } if *n > level => *n - 1,
            _ => *n,
        };
        return Ok(Term::Var(shifted));
    }
    rebuild(term, |child, bound| {
        rewrite(
            child,
            if bound { op.under()? } else { op },
            depth + 1,
            count,
            budget,
        )
    })
}

pub(crate) fn shift(term: &Term, delta: i32, cutoff: u32, budget: &mut Budget) -> KResult<Term> {
    validate_shape(term, budget)?;
    rewrite(
        term,
        Rewrite::Shift {
            delta: i64::from(delta),
            cutoff,
        },
        0,
        &mut 0,
        budget,
    )
}

pub(crate) fn instantiate(body: &Term, arg: &Term, budget: &mut Budget) -> KResult<Term> {
    validate_shape(body, budget)?;
    validate_shape(arg, budget)?;
    rewrite(
        body,
        Rewrite::Instantiate { arg, level: 0 },
        0,
        &mut 0,
        budget,
    )
}

fn app(f: Term, x: Term) -> Term {
    Term::App(Box::new(f), Box::new(x))
}
fn normalize_at(term: &Term, depth: usize, budget: &mut Budget) -> KResult<Term> {
    // Computational recursion (including reduction recursion) also consumes
    // the depth budget, even when the object term itself is shallow.
    budget.tick(depth)?;
    let mut output_nodes = 1;
    let normal = rebuild(term, |child, _| {
        let normal_child = normalize_at(child, depth + 1, budget)?;
        // Account before retaining each completed child. Expanded siblings
        // cannot accumulate into an unchecked oversized parent.
        visit(&normal_child, 1, &mut output_nodes, budget)?;
        Ok(normal_child)
    })?;
    use Term::*;
    match normal {
        App(f, x) => match *f {
            Lam(_, body) => {
                let instantiated = instantiate(&body, &x, budget)?;
                normalize_at(&instantiated, depth + 1, budget)
            }
            f => Ok(app(f, *x)),
        },
        Fst(p) => match *p {
            Pair { first, .. } => Ok(*first),
            p => Ok(Fst(Box::new(p))),
        },
        Snd(p) => match *p {
            Pair { second, .. } => Ok(*second),
            p => Ok(Snd(Box::new(p))),
        },
        Transport {
            ty,
            from,
            to,
            motive,
            proof,
            value,
        } => match *proof {
            Refl { .. } => Ok(*value),
            p => Ok(Transport {
                ty,
                from,
                to,
                motive,
                proof: Box::new(p),
                value,
            }),
        },
        BoolElim {
            motive,
            false_case,
            true_case,
            scrutinee,
        } => match *scrutinee {
            False => Ok(*false_case),
            True => Ok(*true_case),
            scrutinee => Ok(BoolElim {
                motive,
                false_case,
                true_case,
                scrutinee: Box::new(scrutinee),
            }),
        },
        UnitElim {
            motive,
            star_case,
            scrutinee,
        } => match *scrutinee {
            Star => Ok(*star_case),
            scrutinee => Ok(UnitElim {
                motive,
                star_case,
                scrutinee: Box::new(scrutinee),
            }),
        },
        // EmptyElim has no constructor, hence no computation rule.
        // Its recursively normalized motive/scrutinee are retained.
        NatElim {
            motive,
            base,
            step,
            scrutinee,
        } => match *scrutinee {
            Zero => Ok(*base),
            Succ(n) => {
                // P(0) = base, P(succ n) = step n (rec n).
                // Preflight exact size and depth of the iota redex before
                // duplicating the predecessor and step. The three virtual
                // nodes are the two Apps and the recursive NatElim.
                let mut redex_nodes = 3;
                budget.tick(0)?;
                budget.tick(1)?;
                budget.tick(1)?;
                for child in [&*step, &*n, &*motive, &*base, &*step, &*n] {
                    visit(child, 2, &mut redex_nodes, budget)?;
                }
                let predecessor = shift(&n, 0, 0, budget)?;
                let recursive = NatElim {
                    motive,
                    base,
                    step: Box::new(shift(&step, 0, 0, budget)?),
                    scrutinee: n,
                };
                let redex = app(app(*step, predecessor), recursive);
                normalize_at(&redex, depth + 1, budget)
            }
            scrutinee => Ok(NatElim {
                motive,
                base,
                step,
                scrutinee: Box::new(scrutinee),
            }),
        },
        other => Ok(other),
    }
}
pub(crate) fn normalize(term: &Term, budget: &mut Budget) -> KResult<Term> {
    validate_shape(term, budget)?;
    normalize_at(term, 0, budget)
}

#[cfg(test)]
mod tests {
    use super::super::Limits;
    use super::*;
    fn b(t: Term) -> Box<Term> {
        Box::new(t)
    }
    fn budget() -> Budget {
        Budget::new(Limits::default()).unwrap()
    }
    fn lam(domain: Term, body: Term) -> Term {
        Term::Lam(b(domain), b(body))
    }
    fn succ(t: Term) -> Term {
        Term::Succ(b(t))
    }
    #[test]
    fn shift_tracks_binder_scope_and_checks_index_range() {
        let t = Term::Pi(
            b(Term::Var(0)),
            b(Term::Sigma(
                b(Term::Var(1)),
                b(app(Term::Var(1), Term::Var(2))),
            )),
        );
        let shifted = Term::Pi(
            b(Term::Var(2)),
            b(Term::Sigma(
                b(Term::Var(3)),
                b(app(Term::Var(1), Term::Var(4))),
            )),
        );
        assert_eq!(shift(&t, 2, 0, &mut budget()).unwrap(), shifted);
        assert!(matches!(
            shift(&Term::Var(0), -1, 0, &mut budget()),
            Err(KernelError::Invalid(_))
        ));
        assert!(matches!(
            shift(&Term::Var(2), -1, 2, &mut budget()),
            Err(KernelError::Invalid(_))
        ));
        assert!(matches!(
            shift(&Term::Var(u32::MAX), 1, 0, &mut budget()),
            Err(KernelError::Invalid(_))
        ));
        assert!(matches!(
            shift(&lam(Term::Nat, Term::Zero), 1, u32::MAX, &mut budget()),
            Err(KernelError::Invalid(_))
        ));
    }
    #[test]
    fn instantiate_removes_exactly_the_innermost_free_binder_without_capture() {
        let body = lam(
            Term::Var(0),
            app(Term::Var(1), app(Term::Var(0), Term::Var(2))),
        );
        let arg = Term::Var(0);
        let expected = lam(
            Term::Var(0),
            app(Term::Var(1), app(Term::Var(0), Term::Var(1))),
        );
        assert_eq!(instantiate(&body, &arg, &mut budget()).unwrap(), expected);
        let replacement = lam(Term::Nat, Term::Var(0));
        assert_eq!(
            instantiate(&lam(Term::Nat, Term::Var(1)), &replacement, &mut budget()).unwrap(),
            lam(Term::Nat, replacement)
        );
    }
    #[test]
    fn beta_normalizes_under_binders_and_preserves_neutrals() {
        let t = app(lam(Term::Nat, lam(Term::Nat, Term::Var(1))), Term::Var(0));
        assert_eq!(
            normalize(&t, &mut budget()).unwrap(),
            lam(Term::Nat, Term::Var(1))
        );
        let t = lam(
            Term::Nat,
            app(lam(Term::Nat, succ(Term::Var(0))), Term::Var(0)),
        );
        assert_eq!(
            normalize(&t, &mut budget()).unwrap(),
            lam(Term::Nat, succ(Term::Var(0)))
        );
        let neutral = app(Term::Var(0), Term::Zero);
        assert_eq!(normalize(&neutral, &mut budget()).unwrap(), neutral);
    }
    #[test]
    fn sigma_projections_and_transport_refl_normalize() {
        let sigma = Term::Sigma(b(Term::Nat), b(Term::Nat));
        let pair = Term::Pair {
            sigma: b(sigma),
            first: b(Term::Zero),
            second: b(succ(Term::Zero)),
        };
        assert_eq!(
            normalize(&Term::Fst(b(pair.clone())), &mut budget()).unwrap(),
            Term::Zero
        );
        assert_eq!(
            normalize(&Term::Snd(b(pair)), &mut budget()).unwrap(),
            succ(Term::Zero)
        );
        let transport = Term::Transport {
            ty: b(Term::Nat),
            from: b(Term::Zero),
            to: b(Term::Zero),
            motive: b(lam(Term::Nat, Term::Nat)),
            proof: b(Term::Refl {
                ty: b(Term::Nat),
                value: b(Term::Zero),
            }),
            value: b(succ(Term::Zero)),
        };
        assert_eq!(
            normalize(&transport, &mut budget()).unwrap(),
            succ(Term::Zero)
        );
    }
    #[test]
    fn nat_elimination_reduces_zero_successor_and_neutral_scrutinees() {
        let fold = |scrutinee| Term::NatElim {
            motive: b(lam(Term::Nat, Term::Nat)),
            base: b(Term::Zero),
            step: b(lam(Term::Nat, lam(Term::Nat, succ(Term::Var(0))))),
            scrutinee: b(scrutinee),
        };
        assert_eq!(
            normalize(&fold(Term::Zero), &mut budget()).unwrap(),
            Term::Zero
        );
        assert_eq!(
            normalize(&fold(succ(succ(succ(Term::Zero)))), &mut budget()).unwrap(),
            succ(succ(succ(Term::Zero)))
        );
        let neutral = fold(Term::Var(2));
        assert_eq!(normalize(&neutral, &mut budget()).unwrap(), neutral);
    }
    #[test]
    fn budget_stops_depth_nodes_universe_and_reductions() {
        let mut depth = Budget::new(Limits {
            max_depth: 1,
            ..Limits::default()
        })
        .unwrap();
        assert!(matches!(
            validate_shape(&succ(succ(Term::Zero)), &mut depth),
            Err(KernelError::ResourceLimit(_))
        ));
        let mut nodes = Budget::new(Limits {
            max_nodes: 5,
            ..Limits::default()
        })
        .unwrap();
        let body = app(Term::Var(0), Term::Var(0));
        let arg = succ(succ(Term::Zero));
        assert!(matches!(
            instantiate(&body, &arg, &mut nodes),
            Err(KernelError::ResourceLimit(_))
        ));
        let mut sorts = Budget::new(Limits {
            max_universe: 1,
            ..Limits::default()
        })
        .unwrap();
        assert!(matches!(
            validate_shape(&Term::Sort(2), &mut sorts),
            Err(KernelError::ResourceLimit(_))
        ));
        let mut fuel = Budget::new(Limits {
            steps: 1,
            ..Limits::default()
        })
        .unwrap();
        assert!(matches!(
            normalize(&succ(Term::Zero), &mut fuel),
            Err(KernelError::ResourceLimit(_))
        ));
        // Untyped divergent terms are not exposed through the type checker;
        // even internally, normalization must eventually reject.
        let l = lam(Term::Nat, app(Term::Var(0), Term::Var(0)));
        let omega = app(l.clone(), l);
        assert!(matches!(
            normalize(&omega, &mut budget()),
            Err(KernelError::ResourceLimit(_))
        ));
    }
}

#[cfg(test)]
mod finite_tests {
    use super::*;
    fn b(t: Term) -> Box<Term> {
        Box::new(t)
    }
    fn budget() -> Budget {
        Budget::new(super::super::Limits::default()).unwrap()
    }
    #[test]
    fn finite_eliminators_shift_every_child_without_implicit_binder() {
        let bool_term = |n| Term::BoolElim {
            motive: b(Term::Var(n)),
            false_case: b(Term::Var(n + 1)),
            true_case: b(Term::Var(n + 2)),
            scrutinee: b(Term::Var(n + 3)),
        };
        let unit_term = |n| Term::UnitElim {
            motive: b(Term::Var(n)),
            star_case: b(Term::Var(n + 1)),
            scrutinee: b(Term::Var(n + 2)),
        };
        let empty_term = |n| Term::EmptyElim {
            motive: b(Term::Var(n)),
            scrutinee: b(Term::Var(n + 1)),
        };
        for (original, shifted) in [
            (bool_term(0), bool_term(1)),
            (unit_term(0), unit_term(1)),
            (empty_term(0), empty_term(1)),
        ] {
            assert_eq!(shift(&original, 1, 0, &mut budget()).unwrap(), shifted);
            assert_eq!(
                instantiate(&shifted, &Term::True, &mut budget()).unwrap(),
                original
            );
        }
        // Explicit motive lambda introduces exactly one local binder; the
        // surrounding eliminated binder occurrence in its body shifts.
        let t = Term::BoolElim {
            motive: b(Term::Lam(b(Term::Bool), b(Term::Var(1)))),
            false_case: b(Term::Var(0)),
            true_case: b(Term::Var(1)),
            scrutinee: b(Term::False),
        };
        let expected = Term::BoolElim {
            motive: b(Term::Lam(b(Term::Bool), b(Term::Var(3)))),
            false_case: b(Term::Var(2)),
            true_case: b(Term::Var(0)),
            scrutinee: b(Term::False),
        };
        // Replace surrounding index 0 with free index 2; under motive's
        // lambda this argument is lifted once, not captured.
        assert_eq!(
            instantiate(&t, &Term::Var(2), &mut budget()).unwrap(),
            expected
        );
    }
    #[test]
    fn iota_reduces_recursively_normalized_scrutinee_and_preserves_neutrals() {
        let motive = Term::Lam(b(Term::Bool), b(Term::Nat));
        let select = |s| Term::BoolElim {
            motive: b(motive.clone()),
            false_case: b(Term::Zero),
            true_case: b(Term::Succ(b(Term::Zero))),
            scrutinee: b(s),
        };
        let beta = app(Term::Lam(b(Term::Bool), b(Term::Var(0))), Term::True);
        assert_eq!(
            normalize(&select(beta), &mut budget()).unwrap(),
            Term::Succ(b(Term::Zero))
        );
        assert_eq!(
            normalize(&select(Term::Var(0)), &mut budget()).unwrap(),
            select(Term::Var(0))
        );
        let unit_motive = Term::Lam(b(Term::Unit), b(Term::Nat));
        let unit = |s| Term::UnitElim {
            motive: b(unit_motive.clone()),
            star_case: b(Term::Zero),
            scrutinee: b(s),
        };
        assert_eq!(
            normalize(&unit(Term::Star), &mut budget()).unwrap(),
            Term::Zero
        );
        assert_eq!(
            normalize(&unit(Term::Var(0)), &mut budget()).unwrap(),
            unit(Term::Var(0))
        );
        let e = Term::EmptyElim {
            motive: b(Term::Lam(b(Term::Empty), b(Term::Nat))),
            scrutinee: b(Term::Var(0)),
        };
        assert_eq!(normalize(&e, &mut budget()).unwrap(), e);
    }
}
