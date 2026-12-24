//! Named syntax elaboration only. The kernel is the sole authority on typing.
use super::{Globals, Node, NodeKind, valid_name};
use crate::kernel::{Budget, KResult, KernelError, Limits, Term};

fn invalid(at: usize, message: impl AsRef<str>) -> KernelError {
    KernelError::Invalid(format!("byte {at}: {}", message.as_ref()))
}
fn exhausted(at: usize, message: impl AsRef<str>) -> KernelError {
    KernelError::ResourceLimit(format!("byte {at}: {}", message.as_ref()))
}
fn atom(node: &Node) -> KResult<&str> {
    match &node.kind {
        NodeKind::Atom(s) => Ok(s),
        NodeKind::List(_) => Err(invalid(node.offset, "expected an atom")),
    }
}
fn name(node: &Node) -> KResult<&str> {
    let n = atom(node)?;
    if !valid_name(n) || n == "var" {
        return Err(invalid(
            node.offset,
            format!("invalid or reserved identifier '{n}'"),
        ));
    }
    Ok(n)
}
fn arity<'a>(head: &Node, args: &'a [Node], n: usize) -> KResult<&'a [Node]> {
    if args.len() != n {
        let offset = args.get(n).map_or(head.offset, |t| t.offset);
        return Err(invalid(
            offset,
            format!(
                "'{}' requires {n} operands, found {}",
                atom(head)?,
                args.len()
            ),
        ));
    }
    Ok(args)
}

struct Elaborator<'g, 'n> {
    globals: &'g Globals,
    binders: Vec<&'n str>,
    budget: Budget,
    nodes: usize,
}
impl<'n> Elaborator<'_, 'n> {
    fn account(&mut self, depth: usize, at: usize) -> KResult<()> {
        self.budget.tick(depth).map_err(|e| match e {
            KernelError::ResourceLimit(s) => exhausted(at, s),
            KernelError::Invalid(s) => invalid(at, s),
        })?;
        self.nodes = self
            .nodes
            .checked_add(1)
            .ok_or_else(|| exhausted(at, "expanded module term node count"))?;
        if self.nodes > self.budget.limits.max_nodes {
            return Err(exhausted(at, "expanded module term node count"));
        }
        Ok(())
    }

    /// The globals table contains previously verified *closed* terms. Check
    /// that assumption while counting the whole expansion before cloning,
    /// charging every occurrence against this same output/fuel budget.
    /// No shifting is needed when a genuinely closed term moves under a binder.
    fn preflight(&mut self, term: &Term, depth: usize, bound: u32, at: usize) -> KResult<()> {
        self.account(depth, at)?;
        use Term::*;
        let child_depth = depth + 1;
        let max_universe = self.budget.limits.max_universe;
        let mut child = |t: &Term| self.preflight(t, child_depth, bound, at);
        match term {
            Var(n) if *n >= bound => return Err(invalid(at, "global expansion is not closed")),
            Sort(i) if *i > max_universe => {
                return Err(exhausted(at, "universe level"));
            }
            Var(_) | Sort(_) | Nat | Zero | Bool | False | True | Unit | Star | Empty => {}
            Pi(a, b) | Lam(a, b) | Sigma(a, b) => {
                child(a)?;
                self.preflight(
                    b,
                    child_depth,
                    bound
                        .checked_add(1)
                        .ok_or_else(|| invalid(at, "binder index overflow"))?,
                    at,
                )?;
            }
            App(f, x) => {
                child(f)?;
                child(x)?;
            }
            Fst(p) | Snd(p) | Succ(p) => child(p)?,
            Pair {
                sigma,
                first,
                second,
            } => {
                child(sigma)?;
                child(first)?;
                child(second)?;
            }
            NatElim {
                motive,
                base,
                step,
                scrutinee,
            } => {
                child(motive)?;
                child(base)?;
                child(step)?;
                child(scrutinee)?;
            }
            BoolElim {
                motive,
                false_case,
                true_case,
                scrutinee,
            } => {
                child(motive)?;
                child(false_case)?;
                child(true_case)?;
                child(scrutinee)?;
            }
            UnitElim {
                motive,
                star_case,
                scrutinee,
            } => {
                child(motive)?;
                child(star_case)?;
                child(scrutinee)?;
            }
            EmptyElim { motive, scrutinee } => {
                child(motive)?;
                child(scrutinee)?;
            }
            Eq { ty, lhs, rhs } => {
                child(ty)?;
                child(lhs)?;
                child(rhs)?;
            }
            Refl { ty, value } => {
                child(ty)?;
                child(value)?;
            }
            Transport {
                ty,
                from,
                to,
                motive,
                proof,
                value,
            } => {
                child(ty)?;
                child(from)?;
                child(to)?;
                child(motive)?;
                child(proof)?;
                child(value)?;
            }
        }
        Ok(())
    }
    fn elaborate(&mut self, node: &'n Node, depth: usize) -> KResult<Term> {
        use Term::*;
        if let NodeKind::Atom(s) = &node.kind {
            match s.as_str() {
                "nat" => {
                    self.account(depth, node.offset)?;
                    return Ok(Nat);
                }
                "zero" => {
                    self.account(depth, node.offset)?;
                    return Ok(Zero);
                }
                "bool" | "false" | "true" | "unit" | "star" | "empty" => {
                    self.account(depth, node.offset)?;
                    return Ok(match s.as_str() {
                        "bool" => Bool,
                        "false" => False,
                        "true" => True,
                        "unit" => Unit,
                        "star" => Star,
                        "empty" => Empty,
                        _ => unreachable!(),
                    });
                }
                _ => {}
            }
            name(node)?;
            // Newest binder is index 0. Global fallback is only attempted
            // after looking through all lexical binders.
            if let Some(i) = self.binders.iter().rev().position(|n| *n == s) {
                self.account(depth, node.offset)?;
                let i = u32::try_from(i).map_err(|_| exhausted(node.offset, "de Bruijn index"))?;
                return Ok(Var(i));
            }
            let global = self.globals.get(s).ok_or_else(|| {
                invalid(
                    node.offset,
                    format!("unknown name '{s}' (forward references are not allowed)"),
                )
            })?;
            self.preflight(global, depth, 0, node.offset)?;
            return Ok(global.clone());
        }
        self.account(depth, node.offset)?;
        let NodeKind::List(list) = &node.kind else {
            unreachable!()
        };
        let Some((head, args)) = list.split_first() else {
            return Err(invalid(node.offset, "empty term list"));
        };
        let keyword = atom(head)?;
        let child_depth = depth + 1;
        match keyword {
            "sort" => {
                let args = arity(head, args, 1)?;
                let raw = atom(&args[0])?;
                if raw.is_empty() || !raw.bytes().all(|c| c.is_ascii_digit()) {
                    return Err(invalid(
                        args[0].offset,
                        "expected a decimal universe number",
                    ));
                }
                let i = raw
                    .parse::<u32>()
                    .map_err(|_| invalid(args[0].offset, "universe number outside u32"))?;
                if i > self.budget.limits.max_universe {
                    return Err(exhausted(args[0].offset, "universe level"));
                }
                Ok(Sort(i))
            }
            "pi" | "lam" | "sigma" => {
                let a = arity(head, args, 3)?;
                let n = name(&a[0])?;
                let domain = Box::new(self.elaborate(&a[1], child_depth)?);
                self.binders.push(n);
                let body = self.elaborate(&a[2], child_depth).map(Box::new);
                self.binders.pop();
                let body = body?;
                Ok(match keyword {
                    "pi" => Pi(domain, body),
                    "lam" => Lam(domain, body),
                    "sigma" => Sigma(domain, body),
                    _ => unreachable!(),
                })
            }
            _ => {
                let mut go = |node: &'n Node| self.elaborate(node, child_depth).map(Box::new);
                Ok(match keyword {
                    "app" => {
                        let a = arity(head, args, 2)?;
                        App(go(&a[0])?, go(&a[1])?)
                    }
                    "pair" => {
                        let a = arity(head, args, 3)?;
                        Pair {
                            sigma: go(&a[0])?,
                            first: go(&a[1])?,
                            second: go(&a[2])?,
                        }
                    }
                    "fst" => {
                        let a = arity(head, args, 1)?;
                        Fst(go(&a[0])?)
                    }
                    "snd" => {
                        let a = arity(head, args, 1)?;
                        Snd(go(&a[0])?)
                    }
                    "succ" => {
                        let a = arity(head, args, 1)?;
                        Succ(go(&a[0])?)
                    }
                    "nat-elim" => {
                        let a = arity(head, args, 4)?;
                        NatElim {
                            motive: go(&a[0])?,
                            base: go(&a[1])?,
                            step: go(&a[2])?,
                            scrutinee: go(&a[3])?,
                        }
                    }
                    "bool-elim" => {
                        let a = arity(head, args, 4)?;
                        BoolElim {
                            motive: go(&a[0])?,
                            false_case: go(&a[1])?,
                            true_case: go(&a[2])?,
                            scrutinee: go(&a[3])?,
                        }
                    }
                    "unit-elim" => {
                        let a = arity(head, args, 3)?;
                        UnitElim {
                            motive: go(&a[0])?,
                            star_case: go(&a[1])?,
                            scrutinee: go(&a[2])?,
                        }
                    }
                    "empty-elim" => {
                        let a = arity(head, args, 2)?;
                        EmptyElim {
                            motive: go(&a[0])?,
                            scrutinee: go(&a[1])?,
                        }
                    }
                    "eq" => {
                        let a = arity(head, args, 3)?;
                        Eq {
                            ty: go(&a[0])?,
                            lhs: go(&a[1])?,
                            rhs: go(&a[2])?,
                        }
                    }
                    "refl" => {
                        let a = arity(head, args, 2)?;
                        Refl {
                            ty: go(&a[0])?,
                            value: go(&a[1])?,
                        }
                    }
                    "transport" => {
                        let a = arity(head, args, 6)?;
                        Transport {
                            ty: go(&a[0])?,
                            from: go(&a[1])?,
                            to: go(&a[2])?,
                            motive: go(&a[3])?,
                            proof: go(&a[4])?,
                            value: go(&a[5])?,
                        }
                    }
                    "var" => {
                        return Err(invalid(
                            head.offset,
                            "explicit de Bruijn variables are not allowed; use a scoped identifier",
                        ));
                    }
                    _ => {
                        return Err(invalid(
                            head.offset,
                            format!("unknown term constructor '{keyword}'"),
                        ));
                    }
                })
            }
        }
    }
}

pub(crate) fn elaborate(node: &Node, globals: &Globals, limits: Limits) -> KResult<Term> {
    let budget = Budget::new(limits).map_err(|e| match e {
        KernelError::ResourceLimit(s) => exhausted(node.offset, s),
        KernelError::Invalid(s) => invalid(node.offset, s),
    })?;
    Elaborator {
        globals,
        binders: vec![],
        budget,
        nodes: 0,
    }
    .elaborate(node, 0)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn a(s: &str) -> Node {
        Node {
            offset: 7,
            kind: NodeKind::Atom(s.into()),
        }
    }
    fn l(ns: Vec<Node>) -> Node {
        Node {
            offset: 3,
            kind: NodeKind::List(ns),
        }
    }
    fn b(t: Term) -> Box<Term> {
        Box::new(t)
    }
    fn call(name: &str, args: Vec<Node>) -> Node {
        let mut ns = vec![a(name)];
        ns.extend(args);
        l(ns)
    }
    fn elab(n: Node) -> KResult<Term> {
        elaborate(&n, &Globals::new(), Limits::default())
    }
    #[test]
    fn lexical_binding_domains_and_shadowing() {
        use Term::*;
        let node = call(
            "lam",
            vec![a("x"), a("nat"), call("lam", vec![a("x"), a("x"), a("x")])],
        );
        assert_eq!(
            elab(node).unwrap(),
            Lam(b(Nat), b(Lam(b(Var(0)), b(Var(0)))))
        );
        let node = call(
            "pi",
            vec![
                a("A"),
                call("sort", vec![a("0")]),
                call("sigma", vec![a("v"), a("A"), a("A")]),
            ],
        );
        assert_eq!(
            elab(node).unwrap(),
            Pi(b(Sort(0)), b(Sigma(b(Var(0)), b(Var(1)))))
        );
        let node = call("lam", vec![a("x"), a("x"), a("x")]);
        assert!(
            matches!(elab(node),Err(KernelError::Invalid(s)) if s.contains("byte 7")&&s.contains("unknown name"))
        );
    }
    #[test]
    fn checked_global_expands_as_closed_value_and_can_be_shadowed() {
        let mut globals = Globals::new();
        let val = Term::Lam(b(Term::Nat), b(Term::Var(0)));
        globals.insert("id".into(), val.clone());
        let under_binder = call("lam", vec![a("x"), a("nat"), a("id")]);
        assert_eq!(
            elaborate(&under_binder, &globals, Limits::default()).unwrap(),
            Term::Lam(b(Term::Nat), b(val))
        );
        let shadowed = call("lam", vec![a("id"), a("nat"), a("id")]);
        assert_eq!(
            elaborate(&shadowed, &globals, Limits::default()).unwrap(),
            Term::Lam(b(Term::Nat), b(Term::Var(0)))
        );
        globals.insert("notClosed".into(), Term::Var(0));
        let bad = call("lam", vec![a("x"), a("nat"), a("notClosed")]);
        assert!(
            matches!(elaborate(&bad,&globals,Limits::default()),Err(KernelError::Invalid(s)) if s.contains("not closed"))
        );
    }
    #[test]
    fn every_constructor_retains_operand_order() {
        use Term::*;
        let ty = a("nat");
        let z = a("zero");
        let s = call("succ", vec![z.clone()]);
        let r = call("refl", vec![ty.clone(), z.clone()]);
        let sig = call("sigma", vec![a("x"), ty.clone(), ty.clone()]);
        let p = call("pair", vec![sig.clone(), z.clone(), s.clone()]);
        let p_ir = Pair {
            sigma: b(Sigma(b(Nat), b(Nat))),
            first: b(Zero),
            second: b(Succ(b(Zero))),
        };
        assert_eq!(
            elab(call("fst", vec![p.clone()])).unwrap(),
            Fst(b(p_ir.clone()))
        );
        assert_eq!(elab(call("snd", vec![p])).unwrap(), Snd(b(p_ir)));
        assert_eq!(
            elab(call("eq", vec![ty.clone(), z.clone(), s.clone()])).unwrap(),
            Eq {
                ty: b(Nat),
                lhs: b(Zero),
                rhs: b(Succ(b(Zero)))
            }
        );
        assert_eq!(
            elab(call("refl", vec![ty.clone(), z.clone()])).unwrap(),
            Refl {
                ty: b(Nat),
                value: b(Zero)
            }
        );
        let mot = call("lam", vec![a("n"), ty.clone(), ty.clone()]);
        let step = call(
            "lam",
            vec![
                a("n"),
                ty.clone(),
                call(
                    "lam",
                    vec![a("ih"), ty.clone(), call("succ", vec![a("ih")])],
                ),
            ],
        );
        let motive = Lam(b(Nat), b(Nat));
        let step_ir = Lam(b(Nat), b(Lam(b(Nat), b(Succ(b(Var(0)))))));
        assert_eq!(
            elab(call(
                "nat-elim",
                vec![mot.clone(), z.clone(), step, s.clone()]
            ))
            .unwrap(),
            NatElim {
                motive: b(motive.clone()),
                base: b(Zero),
                step: b(step_ir),
                scrutinee: b(Succ(b(Zero)))
            }
        );
        assert_eq!(
            elab(call("transport", vec![ty, z.clone(), z, mot, r, s])).unwrap(),
            Transport {
                ty: b(Nat),
                from: b(Zero),
                to: b(Zero),
                motive: b(motive),
                proof: b(Refl {
                    ty: b(Nat),
                    value: b(Zero)
                }),
                value: b(Succ(b(Zero)))
            }
        );
    }
    #[test]
    fn strict_arity_reserved_syntax_and_precise_offsets() {
        for n in [
            call("app", vec![a("nat")]),
            call("zero", vec![]),
            call("var", vec![a("0")]),
            a("var"),
            call("lam", vec![a("var"), a("nat"), a("zero")]),
            call("pi", vec![a("nat"), a("nat"), a("nat")]),
            call("sort", vec![a("-1")]),
            call("sort", vec![a("+0")]),
            call("sort", vec![a("4294967296")]),
            a("free"),
        ] {
            assert!(matches!(elab(n),Err(KernelError::Invalid(s)) if s.contains("byte 7")));
        }
        let mut extra = a("zero");
        extra.offset = 55;
        assert!(
            matches!(elab(call("succ",vec![a("zero"),extra])),Err(KernelError::Invalid(s)) if s.contains("byte 55"))
        );
    }
    #[test]
    fn global_expansion_charges_every_occurrence_and_checks_depth_before_clone() {
        let mut globals = Globals::new();
        globals.insert("n".into(), Term::Succ(b(Term::Succ(b(Term::Zero)))));
        let repeated = call("app", vec![a("n"), a("n")]);
        assert!(
            matches!(elaborate(&repeated,&globals,Limits{max_nodes:6,..Limits::default()}),Err(KernelError::ResourceLimit(s)) if s.contains("byte 7"))
        );
        assert!(
            matches!(elaborate(&repeated,&globals,Limits{steps:6,..Limits::default()}),Err(KernelError::ResourceLimit(s)) if s.contains("byte 7"))
        );
        assert!(
            elaborate(
                &repeated,
                &globals,
                Limits {
                    max_nodes: 7,
                    steps: 7,
                    ..Limits::default()
                }
            )
            .is_ok()
        );
        let nested = call("lam", vec![a("x"), a("nat"), a("n")]);
        assert!(
            matches!(elaborate(&nested,&globals,Limits{max_depth:2,..Limits::default()}),Err(KernelError::ResourceLimit(s)) if s.contains("byte 7"))
        );
        assert!(
            matches!(elaborate(&call("sort",vec![a("2")]),&globals,Limits{max_universe:1,..Limits::default()}),Err(KernelError::ResourceLimit(s)) if s.contains("byte 7"))
        );
    }
}
