use crate::{
    Finding, QueryOutcome, QueryRecord, Trace, Verdict,
    solver::{self, Answer},
    term::*,
};
use rable_mir::*;
use std::collections::{BTreeSet, HashSet};

struct Failure {
    reason: String,
    verdict: Verdict,
    example: Vec<(String, String)>,
}
impl From<String> for Failure {
    fn from(reason: String) -> Self {
        Self {
            reason,
            verdict: Verdict::Unknown,
            example: vec![],
        }
    }
}
impl From<&str> for Failure {
    fn from(s: &str) -> Self {
        s.to_owned().into()
    }
}
type V<T> = Result<T, Failure>;

#[derive(Clone)]
struct State {
    env: Vec<Option<Term>>,
    assumptions: Vec<String>,
    abstracted: bool,
    // Any repeat of an ordinary block since the last cutpoint is a cycle we
    // have not justified. Recurring annotated cutpoints are closed by induction.
    path: Vec<BlockId>,
    anchors: Vec<(BlockId, Option<Term>)>,
}
struct Engine<'a, 'g, 't, 'p> {
    program: &'a Program,
    graph: &'g crate::calls::Graph<'a>,
    admitted: &'g BTreeSet<&'a str>,
    f: &'a Function,
    decls: Vec<(String, Ty)>,
    domain_constraints: Vec<String>,
    inputs: Vec<(String, String)>,
    old: Vec<Option<Term>>,
    findings: Vec<Finding>,
    seen_checks: BTreeSet<CheckId>,
    visited_blocks: BTreeSet<BlockId>,
    steps: usize,
    queries: usize,
    trace: Option<&'t mut Trace>,
    portable: Option<&'t mut crate::portable::Oracle<'p>>,
}
const MAX_VISITS: usize = 2048;
const MAX_QUERY: usize = 2 * 1024 * 1024;
fn cells(ty: &Ty, depth: usize) -> Option<usize> {
    if depth > 8 {
        return None;
    }
    match ty {
        Ty::Bool | Ty::Unit => Some(1),
        t if integer(t) => Some(1),
        Ty::Enum { .. } if depth == 0 => crate::calls::enum_variants(ty).map(|_| 1),
        Ty::Sum { .. } if depth == 0 => crate::calls::sum_words(ty),
        Ty::Record { .. } if depth == 0 => ty.record_layout().map(|l| l.words),
        Ty::Ref { .. } if depth == 0 && ty.borrowed_slice().is_some() => {
            Some(MAX_SHARED_SLICE_LEN + 3)
        }
        Ty::Ref { .. } if depth == 0 => ty.borrowed_array().map(|(_, n, _)| n),
        Ty::Array(t, n) if depth == 0 && *n <= MAX_CELLS && crate::calls::scalar(t) => Some(*n),
        Ty::Array(t, _) if matches!(t.as_ref(), Ty::Record { .. }) => {
            ty.owned_record_array_layout().map(|l| l.words)
        }
        Ty::Array(t, n) if *n <= MAX_CELLS => cells(t, depth + 1)?.checked_mul(*n)?.checked_add(1),
        _ => None,
    }
}

pub(super) fn function<'a>(
    program: &'a Program,
    f: &'a Function,
    graph: &crate::calls::Graph<'a>,
    admitted: &BTreeSet<&'a str>,
    trace: Option<&mut Trace>,
    portable: Option<&mut crate::portable::Oracle<'_>>,
) -> (Vec<Finding>, BTreeSet<CheckId>, BTreeSet<BlockId>) {
    let mut e = Engine {
        program,
        graph,
        admitted,
        f,
        decls: vec![],
        domain_constraints: vec![],
        inputs: vec![],
        old: vec![],
        findings: vec![],
        seen_checks: BTreeSet::new(),
        visited_blocks: BTreeSet::new(),
        steps: 0,
        queries: 0,
        trace,
        portable,
    };
    let unreachable_blocks = match e.run() {
        Ok(()) => {
            e.record(
                "all reachable checks and contracts",
                Verdict::Proved,
                vec![],
            );
            // Every branch pruned by the proof traversal has an exact UNSAT
            // result; any uncertain branch fails the whole function. The
            // loop cutpoint traversal covers arbitrary invariant states, not
            // only the first concrete iteration. Thus the complement is a
            // conservative set of unreachable blocks under this function's
            // admitted preconditions. Never grant a Check proof to this set.
            (0..f.blocks.len())
                .filter(|b| !e.visited_blocks.contains(b))
                .collect()
        }
        Err(x) => {
            e.record(&x.reason, x.verdict, x.example);
            BTreeSet::new()
        }
    };
    (e.findings, e.seen_checks, unreachable_blocks)
}
impl Engine<'_, '_, '_, '_> {
    fn record(&mut self, reason: &str, verdict: Verdict, counterexample: Vec<(String, String)>) {
        if !self.findings.iter().any(|x| {
            x.obligation == reason && x.verdict == verdict && x.counterexample == counterexample
        }) {
            self.findings.push(Finding {
                function: self.f.name.clone(),
                obligation: reason.to_owned(),
                verdict,
                counterexample,
            });
        }
    }
    fn fresh(&mut self, ty: &Ty, input: Option<String>) -> V<Term> {
        if self.decls.len() > 4096 {
            return Err("symbolic variable limit".into());
        }
        match ty {
            t if integer(t) || *t == Ty::Bool || crate::calls::enum_type(t) => {
                let name = format!("v{}", self.decls.len());
                self.decls.push((name.clone(), ty.clone()));
                if let Some(label) = input {
                    self.inputs.push((label, name.clone()));
                }
                Ok(Term::a(ty.clone(), name))
            }
            Ty::Unit => Ok(default_term(ty)?),
            Ty::Sum { .. } => {
                let variants =
                    crate::calls::sum_variants(ty).ok_or("invalid sum symbolic layout")?;
                let tag = self.fresh(&Ty::U64, input.clone())?;
                let name = tag.atom()?.to_owned();
                self.domain_constraints
                    .push(format!("(< {name} {})", variants.len()));
                let mut slots = vec![];
                for (i, (variant, fields)) in variants.iter().enumerate() {
                    for (field, ty) in fields.iter().enumerate() {
                        let value = self
                            .fresh(ty, input.as_ref().map(|s| format!("{s}.{variant}.{field}")))?;
                        // Every inactive payload leaf has its exact canonical
                        // value, including any direct child sum tag and all of
                        // its slots under the outer guard. This does not grant
                        // aggregate source equality.
                        inactive_default_constraints(
                            &value,
                            ty,
                            &name,
                            i,
                            &mut self.domain_constraints,
                        )?;
                        slots.push(value);
                    }
                }
                Ok(Term {
                    ty: ty.clone(),
                    repr: Repr::Sum {
                        tag: Box::new(tag),
                        slots,
                    },
                })
            }
            Ty::Record { .. } => {
                let fields =
                    crate::calls::record_fields(ty).ok_or("invalid record symbolic layout")?;
                let mut vals = Vec::with_capacity(fields.len());
                for (field, ty) in fields {
                    vals.push(self.fresh(ty, input.as_ref().map(|s| format!("{s}.{field}")))?);
                }
                Ok(Term {
                    ty: ty.clone(),
                    repr: Repr::Record(vals),
                })
            }
            Ty::Ref { .. } if ty.borrowed_slice().is_some() => {
                let (elem, _) = ty.borrowed_slice().ok_or("invalid symbolic slice type")?;
                let len = self.fresh(&Ty::U64, input.as_ref().map(|s| format!("{s}.len")))?;
                self.domain_constraints
                    .push(format!("(<= {} {MAX_SHARED_SLICE_LEN})", len.atom()?));
                let backing = self.fresh(
                    &Ty::Array(Box::new(elem.clone()), MAX_SHARED_SLICE_LEN),
                    input,
                )?;
                Ok(Term {
                    ty: ty.clone(),
                    repr: Repr::Slice {
                        backing: Box::new(backing),
                        start: Box::new(Term::a(Ty::U64, "0")),
                        len: Box::new(len),
                    },
                })
            }
            Ty::Ref { .. } => {
                let (elem, n, _) = ty
                    .borrowed_array()
                    .ok_or("invalid borrowed array symbolic reference")?;
                let backing = self.fresh(&Ty::Array(Box::new(elem.clone()), n), input)?;
                Ok(Term {
                    ty: ty.clone(),
                    repr: Repr::BorrowedArray(Box::new(backing)),
                })
            }
            Ty::Array(elem, n) => {
                let mut vals = vec![];
                for j in 0..*n {
                    vals.push(self.fresh(elem, input.as_ref().map(|s| format!("{s}[{j}]")))?);
                }
                Ok(Term {
                    ty: ty.clone(),
                    repr: Repr::Array(vals),
                })
            }
            _ => Err("unmodeled reference input".into()),
        }
    }
    /// A mutable slice's geometry is immutable. Forget all active values
    /// but preserve every physical cell outside the selected interval.
    /// This represents every possible admitted callee post-state without
    /// asserting any unproved within-view frame property.
    fn havoc_slice(&mut self, prior: &Term) -> V<Term> {
        let (elem, exclusive) = prior.ty.borrowed_slice().ok_or("expected slice effect")?;
        let Repr::Slice {
            backing,
            start,
            len,
        } = &prior.repr
        else {
            return Err("missing slice effect geometry".into());
        };
        let Ty::Array(t, n) = &backing.ty else {
            return Err("invalid slice effect backing".into());
        };
        if !exclusive
            || elem != t.as_ref()
            || *n > MAX_CELLS
            || backing.array()?.len() != *n
            || start.ty != Ty::U64
            || len.ty != Ty::U64
        {
            return Err("invalid exclusive slice effect shape".into());
        }
        let (s, l) = (start.atom()?, len.atom()?);
        let end = offset(s, l);
        // All arithmetic in interval membership is mathematical. Only
        // actual in-range literal geometry may take the constant shortcut.
        let literal = s
            .parse::<usize>()
            .ok()
            .zip(l.parse::<usize>().ok())
            .and_then(|(base, count)| base.checked_add(count).map(|stop| (base, stop)))
            .filter(|(base, stop)| *stop <= *n && stop - base <= MAX_SHARED_SLICE_LEN);
        let mut cells = Vec::with_capacity(*n);
        for (j, old) in backing.array()?.iter().enumerate() {
            if l == "0" || literal.is_some_and(|(lo, hi)| j < lo || j >= hi) {
                cells.push(old.clone());
            } else {
                let new = self.fresh(elem, None)?;
                if literal.is_some() {
                    cells.push(new);
                } else {
                    cells.push(choose(
                        &format!("(and (<= {s} {j}) (< {j} {end}))"),
                        &new,
                        old,
                    )?);
                }
            }
        }
        Ok(Term {
            ty: prior.ty.clone(),
            repr: Repr::Slice {
                backing: Box::new(Term {
                    ty: backing.ty.clone(),
                    repr: Repr::Array(cells),
                }),
                start: start.clone(),
                len: len.clone(),
            },
        })
    }
    fn query(&mut self, s: &State, extra: &str, model: bool, why: &str) -> V<Answer> {
        self.queries += 1;
        if self.queries > 2048 {
            return Err("verification query budget exhausted".into());
        }
        let mut smt = String::from("(set-option :timeout 2500)\n(set-option :rlimit 1500000)\n");
        for (v, t) in &self.decls {
            smt += &format!(
                "(declare-const {v} {})\n",
                if *t == Ty::Bool { "Bool" } else { "Int" }
            );
        }
        // Declare the complete signature before asserting mathematical ranges.
        // This is equivalent SMT-LIB and makes the independent script grammar strict.
        for (v, t) in &self.decls {
            if integer(t) {
                smt += &format!("(assert {})\n", range(t, v)?);
            } else if crate::calls::enum_type(t) {
                smt += &format!("(assert {})\n", enum_range(t, v)?);
            }
        }
        for a in &self.domain_constraints {
            if smt.len() + a.len() > MAX_QUERY {
                return Err("SMT query size limit".into());
            }
            smt += &format!("(assert {a})\n");
        }
        for a in &s.assumptions {
            if smt.len() + a.len() > MAX_QUERY {
                return Err("SMT query size limit".into());
            }
            smt += &format!("(assert {a})\n");
        }
        if smt.len() + extra.len() > MAX_QUERY {
            return Err("SMT query size limit".into());
        }
        smt += &format!("(assert {extra})\n(check-sat)\n");
        let vars = if model {
            self.inputs.iter().map(|(_, v)| v.clone()).collect()
        } else {
            vec![]
        };
        let prefix = if model { "prove: " } else { "feasible: " };
        // Portable replay consumes only the exact base script and complete
        // declared-variable evidence. Ordinary verification below keeps
        // its existing solver trace and optional input-model retrieval.
        if let Some(oracle) = self.portable.as_deref_mut() {
            let declared = self
                .decls
                .iter()
                .map(|(v, _)| v.clone())
                .collect::<Vec<_>>();
            return Ok(oracle.query(&self.f.name, &format!("{prefix}{why}"), &smt, &declared));
        }
        let charge = smt
            .len()
            .saturating_add(prefix.len())
            .saturating_add(why.len())
            .saturating_add(self.f.name.len())
            .saturating_add(512)
            .saturating_add(vars.iter().map(|v| v.len() + 1).sum::<usize>());
        if self
            .trace
            .as_ref()
            .is_some_and(|trace| !trace.has_room(charge))
        {
            return Err("solver trace budget exhausted; exported queries are partial".into());
        }
        let mut commands = String::new();
        let recording = self.trace.is_some();
        let answer = solver::solve(&smt, &vars, |command| {
            if recording {
                commands += command;
                commands.push('\n');
            }
        });
        if let Some(trace) = self.trace.as_mut() {
            let (outcome, detail) = match &answer {
                Answer::Sat(_) => (QueryOutcome::Sat, None),
                Answer::Unsat => (QueryOutcome::Unsat, None),
                Answer::Unknown(msg) => (QueryOutcome::Unknown, Some(msg.clone())),
            };
            smt += &commands;
            trace.records.push(QueryRecord {
                id: trace.records.len(),
                function: self.f.name.clone(),
                obligation: format!("{prefix}{why}"),
                smtlib: smt,
                outcome,
                detail,
            });
            trace.used += charge;
        }
        Ok(answer)
    }
    fn prove(&mut self, s: &State, goal: &str, why: &str) -> V<()> {
        if goal == "true" || s.assumptions.iter().any(|a| a == goal) {
            return Ok(());
        }
        let answer = self.query(s, &format!("(not {goal})"), true, why)?;
        match answer {
            Answer::Unsat => Ok(()),
            Answer::Unknown(msg) => Err(format!("{why}: {msg}").into()),
            Answer::Sat(values) => {
                let mut example = Vec::new();
                for (n, v) in &self.inputs {
                    let val = values.get(v).ok_or("incomplete input model")?;
                    example.push((n.clone(), val.clone()));
                }
                // Abstract countermodels are candidates, not evidence. Only a
                // concrete replay at an unambiguous point can promote one.
                if s.abstracted && !crate::replay::unique_site(self.f, why) {
                    return Err(format!(
                        "{why}: insufficient invariant (unvalidated inductive countermodel)"
                    )
                    .into());
                }
                if !crate::replay::confirms(self.program, self.f, &example, why) {
                    let reason = if s.abstracted {
                        "insufficient invariant (countermodel not reproduced from entry)"
                    } else {
                        "SAT witness did not reproduce the required MIR failure within replay limits"
                    };
                    return Err(format!("{why}: {reason}").into());
                }
                // Raw tags and inactive fields exist only in the solver
                // witness. After independently replaying the complete value,
                // present nominal variant names and only active payloads.
                let example = crate::replay::display(self.f, &example)
                    .ok_or("cannot format canonical input model")?;
                Err(Failure {
                    reason: why.to_owned(),
                    verdict: Verdict::Refuted,
                    example,
                })
            }
        }
    }

    /// Keep induction cutpoint predicates, their consequences, and
    /// substituted call contracts in the same symbolic quantified form
    /// for functions with loop annotations. Straight-line functions may
    /// instead use the exact finite slice expansion for modular proof
    /// composition. Neither choice changes mathematical semantics.
    fn finite_slice_quantifiers(&self) -> bool {
        !self
            .f
            .blocks
            .iter()
            .any(|b| !b.invariants.is_empty() || b.decreases.is_some())
    }
    fn eval(
        &mut self,
        s: &State,
        e: &Expr,
        mode: Mode,
        result: Option<&Term>,
        why: &str,
    ) -> V<Term> {
        let ctx = Eval {
            locals: &self.f.locals,
            current: &s.env,
            old: &self.old,
            result,
            finite_slice_quantifiers: self.finite_slice_quantifiers(),
        };
        let (t, guards) = ctx.value(e, mode)?;
        if !guards.is_empty() {
            self.prove(
                s,
                &conjunction(&guards),
                &format!("{why}: expression definedness"),
            )?;
        }
        Ok(t)
    }
    fn prop(&mut self, s: &State, e: &Expr, result: Option<&Term>, why: &str) -> V<String> {
        let t = self.eval(s, e, Mode::Math, result, why)?;
        if t.ty != Ty::Bool {
            return Err(format!("{why}: expected bool").into());
        }
        Ok(t.atom()?.to_string())
    }
    fn run(&mut self) -> V<()> {
        let f = self.f;
        if f.blocks.len() > 512 || f.locals.len() > 512 || f.entry >= f.blocks.len() {
            return Err("invalid or oversized function CFG".into());
        }
        if f.locals
            .iter()
            .map(|l| &l.ty)
            .chain([&f.ret])
            .any(|t| cells(t, 0).is_none_or(|n| n > MAX_CELLS))
        {
            return Err("unsupported type, reference, or oversized fixed array".into());
        }
        let mut s = State {
            env: vec![None; f.locals.len()],
            assumptions: vec![],
            path: vec![],
            anchors: vec![],
            abstracted: false,
        };
        let mut labels = HashSet::new();
        for p in &f.params {
            let l = f.locals.get(*p).ok_or("parameter ID out of range")?;
            if s.env[*p].is_some() || !labels.insert(l.name.clone()) {
                return Err("duplicate parameter".into());
            }
            s.env[*p] = Some(self.fresh(&l.ty, Some(l.name.clone()))?);
        }
        self.old = s.env.clone();
        let mut ids = HashSet::new();
        for bb in &f.blocks {
            for st in &bb.statements {
                if let Statement::Check { id, .. } = st
                    && !ids.insert(*id)
                {
                    return Err("duplicate check ID".into());
                }
            }
            if edges(bb).iter().any(|k| *k >= f.blocks.len()) {
                return Err("CFG edge out of range".into());
            }
        }
        for (i, p) in f.requires.iter().enumerate() {
            let t = self.prop(&s, p, None, &format!("requires[{}]", i + 1))?;
            s.assumptions.push(t);
        }
        // Avoid silently passing contradictory preconditions or missing SMT support.
        match self.query(&s, "true", false, "entry preconditions")? {
            Answer::Sat(_) => {}
            Answer::Unsat => {
                return Err("contradictory entry assumptions (vacuous precondition)".into());
            }
            Answer::Unknown(r) => {
                return Err(format!("cannot establish precondition satisfiability: {r}").into());
            }
        }
        self.walk(f.entry, s, 0)
    }
    fn call(
        &mut self,
        s: &mut State,
        dest: LocalId,
        name: &str,
        args: &[Expr],
        site: &str,
    ) -> V<()> {
        if !self.admitted.contains(name) {
            return Err(format!("{site}: callee {name} has not been admitted").into());
        }
        let callee = self.graph.callee(name).ok_or("missing validated callee")?;
        if args.len() != callee.params.len() || !crate::calls::signature_valid(callee) {
            return Err("invalid call signature".into());
        }
        let mut slots = vec![None; callee.locals.len()];
        for (i, (arg, &pid)) in args.iter().zip(&callee.params).enumerate() {
            let value = self.eval(
                s,
                arg,
                Mode::Exec,
                None,
                &format!("{site} call {name} arg[{i}]"),
            )?;
            let parameter = callee.locals.get(pid).ok_or("invalid callee parameter")?;
            if crate::calls::arg_words(&parameter.ty).is_none()
                || parameter.mutable
                || parameter.ty != value.ty
                || slots[pid].is_some()
            {
                return Err("invalid callee argument".into());
            }
            slots[pid] = Some(value);
        }
        // Each prefix of the precondition list establishes definedness of the
        // next expression before that predicate is required. No contract
        // variables from the caller can leak into the callee's namespace.
        for (i, req) in callee.requires.iter().enumerate() {
            let label = format!("{site} call {name} requires[{}]", i + 1);
            let ctx = Eval {
                locals: &callee.locals,
                current: &slots,
                old: &slots,
                result: None,
                finite_slice_quantifiers: self.finite_slice_quantifiers(),
            };
            let (r, guards) = ctx.value(req, Mode::Math)?;
            if r.ty != Ty::Bool {
                return Err("callee requires must be bool".into());
            }
            if !guards.is_empty() {
                self.prove(
                    s,
                    &conjunction(&guards),
                    &format!("{label}: expression definedness"),
                )?;
            }
            let predicate = r.atom()?.to_string();
            self.prove(s, &predicate, &label)?;
            s.assumptions.push(predicate);
        }
        // A verified, total callee may mutate only its disjoint exclusive
        // referents. Preserve its entry slots for old(), and havoc precisely
        // those referents in the post-state. The verified contract constrains
        // the fresh current slots and result jointly; stale equalities refer
        // only to prior immutable symbolic terms, not to the new contents.
        let old_slots = slots.clone();
        let mut writes = Vec::new();
        for (arg, &pid) in args.iter().zip(&callee.params) {
            if let Some((origin, true)) = crate::calls::reference_origin(arg) {
                let fresh = if arg.ty.borrowed_slice().is_some() {
                    self.havoc_slice(
                        old_slots[pid]
                            .as_ref()
                            .ok_or("missing initial slice argument")?,
                    )?
                } else {
                    self.fresh(&arg.ty, None)?
                };
                let dest_value = match &arg.kind {
                    ExprKind::Borrow { .. } => {
                        let Repr::BorrowedArray(backing) = &fresh.repr else {
                            return Err("invalid exclusive reference backing".into());
                        };
                        backing.as_ref().clone()
                    }
                    ExprKind::BorrowSlice { .. } => {
                        let Repr::Slice { backing, .. } = &fresh.repr else {
                            return Err("missing exclusive slice writeback backing".into());
                        };
                        backing.as_ref().clone()
                    }
                    ExprKind::BorrowExclusiveSubslice { parent, .. } => {
                        if *parent != origin {
                            return Err("exclusive subslice parent origin mismatch".into());
                        }
                        // The post-child and caller parent share the exact same
                        // fresh backing. The caller retains its original geometry,
                        // not the child's narrower descriptor.
                        let parent_value = s
                            .env
                            .get(origin)
                            .and_then(Option::as_ref)
                            .ok_or("missing exclusive subslice parent on writeback")?;
                        let Repr::Slice {
                            backing: parent_backing,
                            start,
                            len,
                        } = &parent_value.repr
                        else {
                            return Err("missing exclusive subslice parent geometry".into());
                        };
                        let Repr::Slice {
                            backing: child_backing,
                            ..
                        } = &fresh.repr
                        else {
                            return Err("missing exclusive subslice post-child backing".into());
                        };
                        if parent_value.ty != fresh.ty
                            || parent_backing.ty != child_backing.ty
                            || parent_backing.array()?.len() != child_backing.array()?.len()
                        {
                            return Err("exclusive subslice writeback shape mismatch".into());
                        }
                        Term {
                            ty: parent_value.ty.clone(),
                            repr: Repr::Slice {
                                backing: child_backing.clone(),
                                start: start.clone(),
                                len: len.clone(),
                            },
                        }
                    }
                    ExprKind::Local(_) => fresh.clone(),
                    _ => return Err("invalid exclusive writeback origin".into()),
                };
                if self
                    .f
                    .locals
                    .get(origin)
                    .is_none_or(|l| l.ty != dest_value.ty)
                {
                    return Err("exclusive writeback type mismatch".into());
                }
                writes.push((origin, dest_value));
                slots[pid] = Some(fresh);
            }
        }
        let result = self.fresh(&callee.ret, None)?;
        if self.f.locals.get(dest).is_none_or(|d| d.ty != result.ty) {
            return Err("call result type mismatch".into());
        }
        for post in &callee.ensures {
            let ctx = Eval {
                locals: &callee.locals,
                current: &slots,
                old: &old_slots,
                result: Some(&result),
                finite_slice_quantifiers: self.finite_slice_quantifiers(),
            };
            let (r, guards) = ctx.value(post, Mode::Math)?;
            if r.ty != Ty::Bool {
                return Err("callee ensures must be bool".into());
            }
            s.assumptions.extend(guards);
            s.assumptions.push(r.atom()?.to_owned());
        }
        for (origin, value) in writes {
            s.env[origin] = Some(value);
        }
        s.env[dest] = Some(result);
        s.abstracted = true; // the fresh symbol may not denote the actual value
        Ok(())
    }

    fn walk(&mut self, id: BlockId, mut s: State, depth: usize) -> V<()> {
        self.steps += 1;
        if depth > 192 || self.steps > MAX_VISITS {
            return Err("control-flow verification budget exhausted".into());
        }
        let f = self.f;
        let b = &f.blocks[id];
        self.visited_blocks.insert(id);
        let label = format!("bb{id}");
        if !b.invariants.is_empty() || b.decreases.is_some() {
            let back = s.anchors.iter().find(|(h, _)| *h == id).cloned();
            for (j, p) in b.invariants.iter().enumerate() {
                let why = format!(
                    "{label} invariant[{}] {}",
                    j + 1,
                    if back.is_some() {
                        "preservation"
                    } else {
                        "initialization"
                    }
                );
                let v = self.prop(&s, p, None, &why)?;
                self.prove(&s, &v, &why)?;
            }
            if let Some((_, saved)) = back {
                if f.total && saved.is_none() {
                    return Err(format!("{label}: total cycle lacks a decreases measure").into());
                }
                if let (Some(m), Some(old)) = (&b.decreases, saved) {
                    let t = self.eval(&s, m, Mode::Math, None, "loop measure")?;
                    let (x, y) = (old.atom()?, t.atom()?);
                    // Both endpoints are nonnegative, so '<' is well founded.
                    self.prove(
                        &s,
                        &format!("(and (<= 0 {x}) (<= 0 {y}) (< {y} {x}))"),
                        &format!("{label} decreases"),
                    )?;
                }
                return Ok(());
            }
            // Conservatively havoc all initialized locals modified on any path
            // from this header back to itself before reaching an enclosing header.
            // Old input terms and facts about unchanged locals remain valid.
            let kill = self.writes_in_cycle(id, &s.anchors);
            if !kill.is_empty() {
                s.abstracted = true;
                for l in kill {
                    let decl = f.locals.get(l).ok_or("invalid assignment local")?;
                    if let Some(prior) = s.env[l].as_ref() {
                        s.env[l] = Some(if decl.ty.borrowed_slice().is_some() {
                            self.havoc_slice(prior)?
                        } else {
                            self.fresh(&decl.ty, None)?
                        });
                    }
                }
            }
            for p in &b.invariants {
                let v = self.prop(&s, p, None, "invariant definedness")?;
                s.assumptions.push(v);
            }
            let saved = if let Some(m) = &b.decreases {
                let t = self.eval(&s, m, Mode::Math, None, "loop measure")?;
                if !integer(&t.ty) {
                    return Err("decreases must be an integer".into());
                }
                Some(t)
            } else {
                None
            };
            s.anchors.push((id, saved));
            s.path.clear();
        } else if s.path.contains(&id) {
            return Err(format!("{label}: cycle without a supported invariant cutpoint").into());
        }
        s.path.push(id);
        for (n, stmt) in b.statements.iter().enumerate() {
            let loc = format!("{label}:{n}");
            match stmt {
                Statement::Check {
                    id,
                    kind,
                    predicate,
                    ..
                } => {
                    let why = format!("{loc} {kind:?} check #{id}");
                    let v = self.prop(&s, predicate, None, &why)?;
                    self.prove(&s, &v, &why)?;
                    s.assumptions.push(v);
                    self.seen_checks.insert(*id);
                }
                Statement::Call {
                    dest,
                    function,
                    args,
                } => self.call(&mut s, *dest, function, args, &loc)?,
                Statement::Assign { place, value } => {
                    let v = self.eval(&s, value, Mode::Exec, None, &loc)?;
                    match place {
                        Place::Local(l) => {
                            if f.locals.get(*l).is_none_or(|x| x.ty != v.ty) {
                                return Err("assignment type mismatch".into());
                            }
                            s.env[*l] = Some(v);
                        }
                        Place::Field { local, path } => {
                            let decl = f.locals.get(*local).ok_or("invalid record field owner")?;
                            if !decl.mutable || f.params.contains(local) {
                                return Err(
                                    "record field update requires mutable owned nonparameter root"
                                        .into(),
                                );
                            }
                            let root = s
                                .env
                                .get(*local)
                                .and_then(Option::as_ref)
                                .ok_or("uninitialized record field owner")?;
                            if root.ty != decl.ty {
                                return Err("record field owner type mismatch".into());
                            }
                            s.env[*local] = Some(replace_record_field(root, path, &v)?);
                        }
                        Place::FieldIndex { local, path, index } => {
                            let decl = f
                                .locals
                                .get(*local)
                                .ok_or("invalid record array field owner")?;
                            if !decl.mutable || f.params.contains(local) {
                                return Err("record array field update requires mutable owned nonparameter root".into());
                            }
                            // The RHS was evaluated before entering this
                            // arm. The index is evaluated next, then read
                            // the current root (source effects producing
                            // either operand have already been lowered).
                            let ix = self.eval(&s, index, Mode::Exec, None, &loc)?;
                            let root = s
                                .env
                                .get(*local)
                                .and_then(Option::as_ref)
                                .ok_or("uninitialized record array field owner")?;
                            if root.ty != decl.ty {
                                return Err("record array field owner type mismatch".into());
                            }
                            let array = record_field_at(root, path)?;
                            let Ty::Array(elem, n) = &array.ty else {
                                return Err("record indexed field must be an array".into());
                            };
                            if !crate::calls::record_field_array(&array.ty)
                                || elem.as_ref() != &v.ty
                                || array.array()?.len() != *n
                            {
                                return Err("invalid indexed record field shape".into());
                            }
                            self.prove(&s, &valid_index(&ix, *n)?, &format!("{loc} store bounds"))?;
                            let updated = store(array, &ix, &v)?;
                            s.env[*local] = Some(replace_record_field(root, path, &updated)?);
                        }
                        Place::DerefIndex { local, index } => {
                            let reference = s
                                .env
                                .get(*local)
                                .and_then(Option::as_ref)
                                .ok_or("uninitialized exclusive reference destination")?;
                            let ix = self.eval(&s, index, Mode::Exec, None, &loc)?;
                            let next = if let Some((elem, exclusive)) =
                                reference.ty.borrowed_slice()
                            {
                                let Repr::Slice {
                                    backing,
                                    start,
                                    len,
                                } = &reference.repr
                                else {
                                    return Err("missing exclusive slice backing".into());
                                };
                                if !exclusive || elem != &v.ty {
                                    return Err("invalid exclusive slice store type".into());
                                }
                                let (physical, guard) = slice_coordinate(backing, start, len, &ix)?;
                                self.prove(&s, &guard, &format!("{loc} store bounds"))?;
                                Term {
                                    ty: reference.ty.clone(),
                                    repr: Repr::Slice {
                                        backing: Box::new(store(backing, &physical, &v)?),
                                        start: start.clone(),
                                        len: len.clone(),
                                    },
                                }
                            } else {
                                let (_, n, exclusive) = reference
                                    .ty
                                    .borrowed_array()
                                    .ok_or("invalid exclusive reference destination")?;
                                let Repr::BorrowedArray(a) = &reference.repr else {
                                    return Err("invalid exclusive array backing".into());
                                };
                                if !exclusive || a.array()?.len() != n {
                                    return Err("invalid exclusive reference store shape".into());
                                }
                                self.prove(
                                    &s,
                                    &valid_index(&ix, n)?,
                                    &format!("{loc} store bounds"),
                                )?;
                                Term {
                                    ty: reference.ty.clone(),
                                    repr: Repr::BorrowedArray(Box::new(store(a, &ix, &v)?)),
                                }
                            };
                            s.env[*local] = Some(next);
                        }
                        Place::Index { local, index } => {
                            let a = s
                                .env
                                .get(*local)
                                .and_then(Option::as_ref)
                                .ok_or("uninitialized array destination")?;
                            let ix = self.eval(&s, index, Mode::Exec, None, &loc)?;
                            self.prove(
                                &s,
                                &valid_index(&ix, a.array()?.len())?,
                                &format!("{loc} store bounds"),
                            )?;
                            s.env[*local] = Some(store(a, &ix, &v)?);
                        }
                    }
                }
            }
        }
        match &b.terminator {
            Terminator::Goto(k) => self.walk(*k, s, depth + 1),
            Terminator::Branch {
                condition,
                then_block,
                else_block,
            } => {
                let t = self.eval(&s, condition, Mode::Exec, None, "branch condition")?;
                if t.ty != Ty::Bool {
                    return Err("branch condition must be bool".into());
                }
                for (k, v) in [
                    (*then_block, t.atom()?.to_owned()),
                    (*else_block, format!("(not {})", t.atom()?)),
                ] {
                    let mut arm = s.clone();
                    arm.assumptions.push(v);
                    match self.query(&arm, "true", false, &format!("{label} -> bb{k}"))? {
                        Answer::Unsat => continue,
                        Answer::Sat(_) => {}
                        Answer::Unknown(r) => {
                            return Err(format!("{label} branch feasibility: {r}").into());
                        }
                    }
                    self.walk(k, arm, depth + 1)?;
                }
                Ok(())
            }
            Terminator::Return(e) => {
                let val = self.eval(&s, e, Mode::Exec, None, "return")?;
                if val.ty != f.ret {
                    return Err("return type mismatch".into());
                }
                for (i, p) in f.ensures.iter().enumerate() {
                    let why = format!("ensures[{}] at {label}", i + 1);
                    let v = self.prop(&s, p, Some(&val), &why)?;
                    self.prove(&s, &v, &why)?;
                }
                Ok(())
            }
            Terminator::Unreachable => {
                self.prove(&s, "false", &format!("{label} claimed unreachable"))
            }
        }
    }
    fn writes_in_cycle(&self, start: usize, active: &[(usize, Option<Term>)]) -> BTreeSet<usize> {
        let blocks = &self.f.blocks;
        let outer: BTreeSet<_> = active.iter().map(|x| x.0).collect();
        let mut fwd = BTreeSet::new();
        let mut stack = vec![start];
        while let Some(k) = stack.pop() {
            if outer.contains(&k) || !fwd.insert(k) {
                continue;
            }
            stack.extend(edges(&blocks[k]));
        }
        let mut back = BTreeSet::new();
        let mut stack = vec![start];
        while let Some(k) = stack.pop() {
            if outer.contains(&k) || !back.insert(k) {
                continue;
            }
            for &p in &fwd {
                if edges(&blocks[p]).contains(&k) {
                    stack.push(p);
                }
            }
        }
        // A non-cyclic annotation is just an assertion; it changes no locals.
        if back.len() == 1 && !edges(&blocks[start]).contains(&start) {
            return BTreeSet::new();
        }
        let mut kill = BTreeSet::new();
        for &k in fwd.intersection(&back) {
            for st in &blocks[k].statements {
                match st {
                    Statement::Assign { place, .. } => {
                        kill.insert(match place {
                            Place::Local(l)
                            | Place::Index { local: l, .. }
                            | Place::DerefIndex { local: l, .. }
                            | Place::Field { local: l, .. }
                            | Place::FieldIndex { local: l, .. } => *l,
                        });
                    }
                    Statement::Call { dest, args, .. } => {
                        kill.insert(*dest);
                        for arg in args {
                            if let Some((owner, true)) = crate::calls::reference_origin(arg) {
                                kill.insert(owner);
                            }
                        }
                    }
                    Statement::Check { .. } => {}
                }
            }
        }
        kill
    }
}
fn edges(b: &BasicBlock) -> Vec<usize> {
    match b.terminator {
        Terminator::Goto(k) => vec![k],
        Terminator::Branch {
            then_block,
            else_block,
            ..
        } => vec![then_block, else_block],
        _ => vec![],
    }
}
