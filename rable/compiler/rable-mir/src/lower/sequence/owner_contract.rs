//! Bounded nonexecuting owner result observations. The source contract
//! grammar maps exactly to typed whole-prefix relations; no other theorem
//! or implicit fact is assumed here.
use super::*;

struct Walker<'a> {
    result: seq::OwnerType,
    params: &'a BTreeMap<&'a str, (LocalId, seq::LocalKind)>,
    shapes: &'a [Ty],
    nominals: &'a Nominals,
    work: &'a mut usize,
    cap: u64,
    states: Vec<seq::OwnerState>,
}

fn call<'a>(e: &'a ast::Expr, expected: &str) -> R<&'a [ast::Expr]> {
    if let E::Call(name, args) = &e.kind
        && name == expected
    {
        Ok(args)
    } else {
        Err(error(e.span, format!("expected owner contract {expected}")))
    }
}

fn result_call(e: &ast::Expr, expected: &str) -> R<()> {
    let args = call(e, expected)?;
    need(
        matches!(args, [arg] if arg.kind == E::Result),
        e.span,
        "owner contract observation must name result",
    )
}

impl Walker<'_> {
    fn charge(&mut self, e: &ast::Expr) -> R<()> {
        *self.work = self
            .work
            .checked_sub(1)
            .ok_or_else(|| error(e.span, "owned sequence owner contract work limit"))?;
        Ok(())
    }

    fn old_owner(&mut self, e: &ast::Expr) -> R<LocalId> {
        self.charge(e)?;
        let E::Old(old) = &e.kind else {
            return Err(error(
                e.span,
                "owner contract requires old(owner_parameter)",
            ));
        };
        let E::Var(name) = &old.kind else {
            return Err(error(e.span, "old owner must be a direct parameter"));
        };
        let (id, kind) = self
            .params
            .get(name.as_str())
            .copied()
            .ok_or_else(|| error(old.span, "unknown owner contract parameter"))?;
        need(
            kind == seq::LocalKind::Owner(self.result),
            old.span,
            "old owner parameter must have exact result owner type",
        )?;
        Ok(id)
    }

    fn identity(&mut self, e: &ast::Expr) -> R<seq::OwnerOrigin> {
        self.charge(e)?;
        match &e.kind {
            E::Call(name, args) if name == "proof_fresh_owner" => {
                need(
                    matches!(args.as_slice(), [arg] if arg.kind == E::Result),
                    e.span,
                    "expected proof_fresh_owner(result)",
                )?;
                Ok(seq::OwnerOrigin::Fresh)
            }
            E::Call(name, args) if name == "proof_same_owner" => {
                let [result, old] = args.as_slice() else {
                    return Err(error(
                        e.span,
                        "expected proof_same_owner(result,old(parameter))",
                    ));
                };
                need(
                    result.kind == E::Result,
                    result.span,
                    "owner identity clause must compare result",
                )?;
                Ok(seq::OwnerOrigin::TransferParam(self.old_owner(old)?))
            }
            _ => Err(error(
                e.span,
                "owner identity ensures must be a single Fresh or TransferParam clause",
            )),
        }
    }

    fn copy_term(&mut self, e: &ast::Expr) -> R<seq::CopyTerm> {
        self.charge(e)?;
        if let E::Var(name) = &e.kind
            && let Some(&(id, kind)) = self.params.get(name.as_str())
        {
            need(
                kind == seq::LocalKind::Value(self.result.shape),
                e.span,
                "owner prefix parameter must be an immutable copy of exact element type",
            )?;
            Ok(seq::CopyTerm::Param(id))
        } else {
            Ok(seq::CopyTerm::Literal(checked_literal(
                &self.shapes[self.result.shape],
                e,
                self.nominals,
                self.work,
            )?))
        }
    }

    fn capacity(&mut self, e: &ast::Expr) -> R<seq::CapacityTerm> {
        self.charge(e)?;
        if let E::Call(name, args) = &e.kind
            && name == "proof_cap"
        {
            let [old] = args.as_slice() else {
                return Err(error(
                    e.span,
                    "capacity observation requires one old owner parameter",
                ));
            };
            return Ok(seq::CapacityTerm::OldCapacity(self.old_owner(old)?));
        }
        let seq::Value::U64(cap) = checked_literal(&Ty::U64, e, self.nominals, self.work)? else {
            return Err(error(e.span, "capacity term must be exact u64 literal"));
        };
        need(
            cap <= self.cap,
            e.span,
            "owner contract capacity outside element profile",
        )?;
        Ok(seq::CapacityTerm::Literal(cap))
    }

    fn old_prefix(&mut self, e: &ast::Expr) -> R<LocalId> {
        self.charge(e)?;
        let [old] = call(e, "proof_prefix")? else {
            return Err(error(
                e.span,
                "old prefix requires exactly one old owner parameter",
            ));
        };
        self.old_owner(old)
    }

    fn prefix(&mut self, e: &ast::Expr) -> R<seq::PrefixTerm> {
        self.charge(e)?;
        match &e.kind {
            E::Array(values) => {
                need(
                    values.len() as u64 <= self.cap,
                    e.span,
                    "owner contract literal prefix exceeds element profile",
                )?;
                Ok(seq::PrefixTerm::Literal(
                    values
                        .iter()
                        .map(|value| self.copy_term(value))
                        .collect::<R<_>>()?,
                ))
            }
            E::Call(name, _) if name == "proof_prefix" => {
                Ok(seq::PrefixTerm::OldPrefix(self.old_prefix(e)?))
            }
            E::Call(name, args) if name == "proof_append" => {
                let [prefix, value] = args.as_slice() else {
                    return Err(error(
                        e.span,
                        "expected one append of an old prefix and exact copy term",
                    ));
                };
                Ok(seq::PrefixTerm::Append {
                    owner_param: self.old_prefix(prefix)?,
                    value: self.copy_term(value)?,
                })
            }
            _ => Err(error(
                e.span,
                "owner contract requires complete literal prefix, old prefix or one append",
            )),
        }
    }

    fn equality<'a>(&mut self, e: &'a ast::Expr, observation: &str) -> R<&'a ast::Expr> {
        self.charge(e)?;
        let E::Binary(BinOp::Eq, left, right) = &e.kind else {
            return Err(error(e.span, "owner state requires exact equality"));
        };
        result_call(left, observation)?;
        Ok(right)
    }

    fn states(&mut self, e: &ast::Expr, depth: usize) -> R<()> {
        self.charge(e)?;
        need(depth <= 64, e.span, "owner contract nesting limit")?;
        match &e.kind {
            E::Binary(BinOp::Or, left, right) => {
                self.states(left, depth + 1)?;
                self.states(right, depth + 1)
            }
            E::Binary(BinOp::And, left, right) => {
                need(
                    self.states.len() < seq::MAX_RETURNS,
                    e.span,
                    "owner contract alternative limit",
                )?;
                // This first grammar is explicit: compare capacity first,
                // then the complete initialized prefix. Neither conjunct
                // may be omitted, replaced or repeated.
                let cap_term = self.equality(left, "proof_cap")?;
                let prefix_term = self.equality(right, "proof_prefix")?;
                let capacity = self.capacity(cap_term)?;
                let prefix = self.prefix(prefix_term)?;
                if let (seq::CapacityTerm::Literal(cap), seq::PrefixTerm::Literal(values)) =
                    (&capacity, &prefix)
                {
                    need(
                        values.len() as u64 <= *cap,
                        prefix_term.span,
                        "literal initialized prefix exceeds declared capacity",
                    )?;
                }
                self.states.push(seq::OwnerState { capacity, prefix });
                Ok(())
            }
            _ => Err(error(
                e.span,
                "owner result state requires capacity and complete prefix equality, or disjunction of those pairs",
            )),
        }
    }
}

pub(super) fn parse(
    f: &ast::Function,
    result: seq::OwnerType,
    params: &BTreeMap<&str, (LocalId, seq::LocalKind)>,
    shapes: &[Ty],
    nominals: &Nominals,
    work: &mut usize,
) -> R<seq::ReturnRelation> {
    let [identity, state] = f.ensures.as_slice() else {
        return Err(error(
            f.span,
            "owner result requires exactly two ensures clauses",
        ));
    };
    let cap = seq::shape(&shapes[result.shape])
        .map_err(|issue| error(f.span, format!("owner contract element shape: {issue:?}")))?
        .cap;
    let mut walker = Walker {
        result,
        params,
        shapes,
        nominals,
        work,
        cap,
        states: vec![],
    };
    let origin = walker.identity(identity)?;
    walker.states(state, 0)?;
    Ok(seq::ReturnRelation::Owner(seq::OwnerRelation {
        origin,
        states: walker.states,
    }))
}
