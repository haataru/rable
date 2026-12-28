//! Source-only typed operation plan for the next private O0 width extension.
//! No route calls this planner yet. Its inputs are exact verified MIR,
//! never caller-supplied guards, machine values or arbitrary code. It does
//! not emit code, interpret arithmetic or expand the old/direct admission.
use super::word_width::{MathValue, Signedness, Width, WordKind};
use rable_logic::VerifiedProgram;
use rable_mir::{
    BinOp, BlockId, CheckKind, Expr, ExprKind, Function, Place, Statement, Terminator, Ty, UnOp,
};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

const MAX_BLOCKS: usize = 256;
const MAX_LOCALS_AND_SCRATCH: usize = 256;
const MAX_DEPTH: usize = 64;
const MAX_ACTIONS: usize = 16_384;

fn error(why: &str) -> String {
    format!("private scalar width plan: {why}")
}
pub(super) fn word(ty: &Ty) -> Result<WordKind, String> {
    WordKind::from_ty(ty).map_err(|why| format!("private scalar width type: {why:?}"))
}
fn int(kind: WordKind) -> bool {
    matches!(kind, WordKind::Integer { .. })
}
fn signed(kind: WordKind) -> bool {
    matches!(
        kind,
        WordKind::Integer {
            sign: Signedness::Signed,
            ..
        }
    )
}
fn count_kind() -> WordKind {
    WordKind::Integer {
        width: Width::W64,
        sign: Signedness::Unsigned,
    }
}

/// Exact adjacent source check, retaining block and statement identity in
/// addition to the proof's function-local numbered check. The original
/// predicate and CheckKind, not merely a proved check with a similar name,
/// must be the guard of this exact typed operation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct GuardSite {
    pub(super) block: BlockId,
    pub(super) statement: usize,
    pub(super) id: u32,
    pub(super) kind: CheckKind,
}
#[derive(Clone, Copy)]
pub(super) struct Adjacent<'s> {
    pub(super) site: GuardSite,
    pub(super) predicate: &'s Expr,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Action {
    Immediate {
        kind: WordKind,
        bits: u64,
    },
    Local {
        local: usize,
        kind: WordKind,
    },
    Spill {
        scratch: usize,
        kind: WordKind,
    },
    Store {
        local: usize,
        kind: WordKind,
    },
    /// Full-word checked add/sub/mul or div/rem. Do NOT mask or normalize
    /// the result to manufacture a successful narrow arithmetic operation.
    Arithmetic {
        op: BinOp,
        kind: WordKind,
        lhs: usize,
        guard: GuardSite,
    },
    CheckedNeg {
        kind: WordKind,
        guard: GuardSite,
    },
    CheckedCast {
        from: WordKind,
        to: WordKind,
        guard: GuardSite,
    },
    /// Finite word operations deliberately truncate to declared width and
    /// then canonicalize (zero/sign extend). Shifts additionally have an
    /// exact checked count. SHR on signed has arithmetic right semantics.
    Finite {
        op: BinOp,
        kind: WordKind,
        lhs: usize,
        shift_guard: Option<GuardSite>,
    },
    FiniteNot {
        kind: WordKind,
    },
    Compare {
        op: BinOp,
        kind: WordKind,
        lhs: usize,
    },
    BoolNot,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum Step {
    Checked(GuardSite),
    Assign(Vec<Action>),
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum Tail {
    Jump(BlockId),
    Branch {
        condition: Vec<Action>,
        yes: BlockId,
        no: BlockId,
    },
    Return(Vec<Action>),
    Trap,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Block {
    // Implicit index is the original source block. For live blocks one
    // step per original statement preserves every qualified source site.
    pub(super) steps: Vec<Step>,
    pub(super) tail: Tail,
}
#[derive(Debug)]
pub(super) struct WidthPlan<'p> {
    pub(super) proof: &'p VerifiedProgram,
    pub(super) function: usize,
    pub(super) parameters: Vec<usize>,
    pub(super) locals: Vec<WordKind>,
    pub(super) scratch_words: usize,
    pub(super) entry: BlockId,
    pub(super) result: WordKind,
    pub(super) blocks: Vec<Block>,
}

fn literal(n: i128, ty: &Ty) -> Expr {
    Expr {
        ty: ty.clone(),
        kind: ExprKind::Int(n),
    }
}
fn binary(op: BinOp, a: Expr, b: Expr) -> Expr {
    Expr {
        ty: Ty::Bool,
        kind: ExprKind::Binary(op, Box::new(a), Box::new(b)),
    }
}
fn fits(value: &Expr, ty: &Ty) -> Expr {
    Expr {
        ty: Ty::Bool,
        kind: ExprKind::Fits {
            ty: ty.clone(),
            value: Box::new(value.clone()),
        },
    }
}
fn division_guard(a: &Expr, b: &Expr) -> Result<Expr, String> {
    let ty = &a.ty;
    let nonzero = binary(BinOp::Ne, b.clone(), literal(0, ty));
    if ty.is_signed_integer() {
        let minimum = ty
            .integer_bounds()
            .ok_or_else(|| error("signed divisor type bounds"))?
            .0;
        let min = binary(BinOp::Eq, a.clone(), literal(minimum, ty));
        let neg_one = binary(BinOp::Eq, b.clone(), literal(-1, ty));
        let safe = Expr {
            ty: Ty::Bool,
            kind: ExprKind::Unary(UnOp::Not, Box::new(binary(BinOp::And, min, neg_one))),
        };
        Ok(binary(BinOp::And, nonzero, safe))
    } else {
        Ok(nonzero)
    }
}
fn bind(
    adjacent: Option<Adjacent<'_>>,
    kind: CheckKind,
    predicate: Expr,
) -> Result<GuardSite, String> {
    let Some(guard) = adjacent else {
        return Err(error(
            "checked operation lacks adjacent original source check",
        ));
    };
    if guard.site.kind != kind || *guard.predicate != predicate {
        return Err(error(
            "checked operation guard kind or exact predicate differs",
        ));
    }
    Ok(guard.site)
}

pub(super) struct Planner<'p> {
    pub(super) locals: &'p [WordKind],
    pub(super) scratch: usize,
    pub(super) actions: usize,
}
impl Planner<'_> {
    pub(super) fn push(&mut self, out: &mut Vec<Action>, action: Action) -> Result<(), String> {
        self.actions = self
            .actions
            .checked_add(1)
            .ok_or_else(|| error("action count overflow"))?;
        if self.actions > MAX_ACTIONS {
            return Err(error("action budget"));
        }
        out.push(action);
        Ok(())
    }

    fn expr(
        &mut self,
        e: &Expr,
        depth: usize,
        scratch: usize,
        guard: Option<Adjacent<'_>>,
        out: &mut Vec<Action>,
    ) -> Result<(), String> {
        if depth > MAX_DEPTH {
            return Err(error("expression depth budget"));
        }
        let kind = word(&e.ty)?;
        match &e.kind {
            ExprKind::Int(n) if int(kind) => {
                let bits = kind
                    .encode(MathValue::Integer(*n))
                    .map_err(|_| error("integer literal outside exact declared width"))?;
                self.push(out, Action::Immediate { kind, bits })
            }
            ExprKind::Bool(b) if kind == WordKind::Bool => self.push(
                out,
                Action::Immediate {
                    kind,
                    bits: kind
                        .encode(MathValue::Bool(*b))
                        .map_err(|why| error(&format!("canonical bool literal: {why:?}")))?,
                },
            ),
            ExprKind::Local(id) => {
                if self.locals.get(*id) != Some(&kind) {
                    return Err(error("source local identity/type mismatch"));
                }
                self.push(out, Action::Local { local: *id, kind })
            }
            ExprKind::Cast(x) => {
                let from = word(&x.ty)?;
                if !int(from) || !int(kind) {
                    return Err(error(
                        "checked cast requires integer source and destination",
                    ));
                }
                let check = bind(guard, CheckKind::Overflow, fits(x, &e.ty))?;
                self.expr(x, depth + 1, scratch, None, out)?;
                self.push(
                    out,
                    Action::CheckedCast {
                        from,
                        to: kind,
                        guard: check,
                    },
                )
            }
            ExprKind::Unary(op, x) => {
                if x.ty != e.ty {
                    return Err(error("unary source/result type differs"));
                }
                let action = match op {
                    UnOp::Not if kind == WordKind::Bool => Action::BoolNot,
                    UnOp::BitNot if int(kind) => Action::FiniteNot { kind },
                    UnOp::Neg if signed(kind) => Action::CheckedNeg {
                        kind,
                        guard: bind(guard, CheckKind::Overflow, fits(e, &e.ty))?,
                    },
                    _ => return Err(error("unsupported unary operation/type")),
                };
                self.expr(x, depth + 1, scratch, None, out)?;
                self.push(out, action)
            }
            ExprKind::Binary(op, a, b) => {
                let lhs = word(&a.ty)?;
                let rhs = word(&b.ty)?;
                let action = match op {
                    BinOp::Add | BinOp::Sub | BinOp::Mul
                        if int(kind) && lhs == kind && rhs == kind =>
                    {
                        Action::Arithmetic {
                            op: *op,
                            kind,
                            lhs: scratch,
                            guard: bind(guard, CheckKind::Overflow, fits(e, &e.ty))?,
                        }
                    }
                    BinOp::Div | BinOp::Rem if int(kind) && lhs == kind && rhs == kind => {
                        Action::Arithmetic {
                            op: *op,
                            kind,
                            lhs: scratch,
                            guard: bind(guard, CheckKind::Division, division_guard(a, b)?)?,
                        }
                    }
                    BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor
                        if int(kind) && lhs == kind && rhs == kind =>
                    {
                        Action::Finite {
                            op: *op,
                            kind,
                            lhs: scratch,
                            shift_guard: None,
                        }
                    }
                    BinOp::Shl | BinOp::Shr if int(kind) && lhs == kind && rhs == count_kind() => {
                        let WordKind::Integer { width, .. } = kind else {
                            return Err(error("shift width absent"));
                        };
                        let predicate = binary(
                            BinOp::Lt,
                            (**b).clone(),
                            literal(i128::from(width.bits()), &Ty::U64),
                        );
                        Action::Finite {
                            op: *op,
                            kind,
                            lhs: scratch,
                            shift_guard: Some(bind(guard, CheckKind::Shift, predicate)?),
                        }
                    }
                    BinOp::Eq | BinOp::Ne if kind == WordKind::Bool && lhs == rhs => {
                        Action::Compare {
                            op: *op,
                            kind: lhs,
                            lhs: scratch,
                        }
                    }
                    BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
                        if kind == WordKind::Bool && lhs == rhs && int(lhs) =>
                    {
                        Action::Compare {
                            op: *op,
                            kind: lhs,
                            lhs: scratch,
                        }
                    }
                    // Runtime source &&/|| uses CFG; do not silently make a
                    // raw short-circuit expression eager.
                    _ => return Err(error("unsupported binary operation/type")),
                };
                // Existing Rable lowering materializes every guarded
                // arithmetic expression. A manually constructed nested
                // checked expression without its own adjacent check is
                // outside this first width subset, even if otherwise valid.
                self.expr(a, depth + 1, scratch, None, out)?;
                let used = scratch
                    .checked_add(1)
                    .ok_or_else(|| error("scratch extent overflow"))?;
                self.scratch = self.scratch.max(used);
                self.push(out, Action::Spill { scratch, kind: lhs })?;
                self.expr(b, depth + 1, used, None, out)?;
                self.push(out, action)
            }
            _ => Err(error("unsupported executable expression")),
        }
    }

    pub(super) fn value(
        &mut self,
        e: &Expr,
        guard: Option<Adjacent<'_>>,
    ) -> Result<Vec<Action>, String> {
        let mut actions = vec![];
        self.expr(e, 0, 0, guard, &mut actions)?;
        Ok(actions)
    }
}

/// Reuse exactly the scalar expression planner in a separate aggregate
/// frame. Scalar local IDs are still original MIR IDs, not flattened stack
/// offsets; prevalidate every expression local against its actual type so
/// a non-scalar local can never be mistaken for a scalar placeholder.
/// Scratch indices remain relative to one evaluational expression bank.
#[cfg(test)]
pub(super) fn plan_projection_free_scalar(
    source: &Function,
    expr: &Expr,
    adjacent: Option<(GuardSite, &Expr)>,
) -> Result<(Vec<Action>, usize), String> {
    fn original_locals(source: &Function, e: &Expr, depth: usize) -> Result<(), String> {
        if depth > MAX_DEPTH {
            return Err(error("expression depth budget"));
        }
        word(&e.ty)?;
        match &e.kind {
            ExprKind::Int(_) | ExprKind::Bool(_) => Ok(()),
            ExprKind::Local(id) => {
                if source.locals.get(*id).map(|local| &local.ty) != Some(&e.ty) {
                    return Err(error("original scalar local identity differs"));
                }
                Ok(())
            }
            ExprKind::Unary(_, x) | ExprKind::Cast(x) => original_locals(source, x, depth + 1),
            ExprKind::Binary(_, a, b) => {
                original_locals(source, a, depth + 1)?;
                original_locals(source, b, depth + 1)
            }
            _ => Err(error("scalar expression requires materialized projections")),
        }
    }
    original_locals(source, expr, 0)?;
    let locals = source
        .locals
        .iter()
        .map(|local| word(&local.ty).unwrap_or(WordKind::Bool))
        .collect::<Vec<_>>();
    let mut planner = Planner {
        locals: &locals,
        scratch: 0,
        actions: 0,
    };
    let ops = planner.value(
        expr,
        adjacent.map(|(site, predicate)| Adjacent { site, predicate }),
    )?;
    Ok((ops, planner.scratch))
}
pub(super) fn edges(tail: &Tail) -> Vec<BlockId> {
    match tail {
        Tail::Jump(to) => vec![*to],
        Tail::Branch { yes, no, .. } if yes == no => vec![*yes],
        Tail::Branch { yes, no, .. } => vec![*yes, *no],
        Tail::Return(_) | Tail::Trap => vec![],
    }
}

// Independently check planned local/scratch reads and typed accumulator
// flow. Scratch is scoped to one expression, not available across MIR
// statements. The checks do not execute arithmetic; they validate roles.
pub(super) fn actions(
    plan: &WidthPlan<'_>,
    ops: &[Action],
    initialized: &mut BTreeSet<usize>,
) -> Result<WordKind, String> {
    validate_actions(&plan.locals, plan.scratch_words, ops, initialized)
}

pub(super) fn validate_actions(
    locals: &[WordKind],
    scratch_words: usize,
    ops: &[Action],
    initialized: &mut BTreeSet<usize>,
) -> Result<WordKind, String> {
    let mut slot = BTreeMap::new();
    let mut register = None;
    let expect = |actual: Option<WordKind>, kind: WordKind| -> Result<(), String> {
        if actual == Some(kind) {
            Ok(())
        } else {
            Err(error("accumulator kind differs from planned operation"))
        }
    };
    let scratch = |slots: &BTreeMap<usize, WordKind>, i, kind| -> Result<(), String> {
        if slots.get(&i) == Some(&kind) {
            Ok(())
        } else {
            Err(error("uninitialized or differently typed scratch slot"))
        }
    };
    for &op in ops {
        match op {
            Action::Immediate { kind, bits } => {
                if !kind.canonical(bits) {
                    return Err(error("noncanonical literal word"));
                }
                register = Some(kind);
            }
            Action::Local { local, kind } => {
                if locals.get(local) != Some(&kind) || !initialized.contains(&local) {
                    return Err(error("uninitialized or differently typed source local"));
                }
                register = Some(kind);
            }
            Action::Spill { scratch: i, kind } => {
                expect(register, kind)?;
                if i >= scratch_words {
                    return Err(error("scratch outside frame"));
                }
                slot.insert(i, kind);
            }
            Action::Store { local, kind } => {
                expect(register, kind)?;
                if locals.get(local) != Some(&kind) {
                    return Err(error("source destination type differs"));
                }
                initialized.insert(local);
            }
            Action::Arithmetic { kind, lhs, .. } => {
                expect(register, kind)?;
                scratch(&slot, lhs, kind)?;
            }
            Action::CheckedNeg { kind, .. } | Action::FiniteNot { kind } => expect(register, kind)?,
            Action::CheckedCast { from, to, .. } => {
                expect(register, from)?;
                register = Some(to);
            }
            Action::Finite { op, kind, lhs, .. } => {
                expect(
                    register,
                    if matches!(op, BinOp::Shl | BinOp::Shr) {
                        count_kind()
                    } else {
                        kind
                    },
                )?;
                scratch(&slot, lhs, kind)?;
                register = Some(kind);
            }
            Action::Compare { kind, lhs, .. } => {
                expect(register, kind)?;
                scratch(&slot, lhs, kind)?;
                register = Some(WordKind::Bool);
            }
            Action::BoolNot => expect(register, WordKind::Bool)?,
        }
    }
    register.ok_or_else(|| error("empty expression plan"))
}

pub(super) fn validate_action_guards(
    ops: &[Action],
    adjacent: Option<GuardSite>,
) -> Result<(), String> {
    let mut guarded = 0;
    for op in ops {
        let guard = match op {
            Action::Arithmetic { op, guard, .. } => {
                let expected = match op {
                    BinOp::Add | BinOp::Sub | BinOp::Mul => CheckKind::Overflow,
                    BinOp::Div | BinOp::Rem => CheckKind::Division,
                    _ => return Err(error("invalid checked arithmetic opcode")),
                };
                if guard.kind != expected {
                    return Err(error("arithmetic guard kind differs"));
                }
                Some(*guard)
            }
            Action::CheckedNeg { guard, .. } | Action::CheckedCast { guard, .. } => {
                if guard.kind != CheckKind::Overflow {
                    return Err(error("negation or cast guard kind differs"));
                }
                Some(*guard)
            }
            Action::Finite {
                op, shift_guard, ..
            } => match (op, shift_guard) {
                (BinOp::Shl | BinOp::Shr, Some(guard)) if guard.kind == CheckKind::Shift => {
                    Some(*guard)
                }
                (BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor, None) => None,
                _ => return Err(error("finite operation lost exact guard classification")),
            },
            _ => None,
        };
        if let Some(guard) = guard {
            guarded += 1;
            if Some(guard) != adjacent || guarded > 1 {
                return Err(error(
                    "planned checked action lost exact adjacent source site",
                ));
            }
        }
    }
    Ok(())
}

// Rebind every admitted checked action to its retained source check again
// at the plan boundary. This does not turn a proof-dead check into proof
// evidence, and a checked action cannot borrow an earlier unrelated check
// through a later source assignment.
fn validate_guard_bindings(plan: &WidthPlan<'_>) -> Result<(), String> {
    let f = plan
        .proof
        .program()
        .functions
        .get(plan.function)
        .ok_or_else(|| error("retained width source identity absent"))?;
    if f.params != plan.parameters {
        return Err(error("retained width formal identities differ"));
    }
    if f.blocks.len() != plan.blocks.len()
        || f.entry != plan.entry
        || word(&f.ret)? != plan.result
        || f.locals
            .iter()
            .map(|l| word(&l.ty))
            .collect::<Result<Vec<_>, _>>()?
            != plan.locals
    {
        return Err(error("retained width source shape differs"));
    }
    for (id, block) in plan.blocks.iter().enumerate() {
        let source = &f.blocks[id];
        if matches!(block.tail, Tail::Trap) {
            if !block.steps.is_empty() || !plan.proof.block_unreachable(&f.name, id) {
                return Err(error("unbound proof-dead trap"));
            }
            continue;
        }
        if block.steps.len() != source.statements.len() {
            return Err(error(
                "planned statements no longer match retained source positions",
            ));
        }
        let mut adjacent = None;
        for (index, (step, statement)) in block.steps.iter().zip(&source.statements).enumerate() {
            match (step, statement) {
                (
                    Step::Checked(site),
                    Statement::Check {
                        id: check, kind, ..
                    },
                ) => {
                    if *site
                        != (GuardSite {
                            block: id,
                            statement: index,
                            id: *check,
                            kind: *kind,
                        })
                        || !plan.proof.check_proved(&f.name, *check)
                    {
                        return Err(error("retained check site no longer proved"));
                    }
                    adjacent = Some(*site);
                }
                (Step::Assign(ops), Statement::Assign { .. }) => {
                    validate_action_guards(ops, adjacent.take())?
                }
                _ => return Err(error("planned source statement kind differs")),
            }
        }
        match &block.tail {
            Tail::Return(ops) | Tail::Branch { condition: ops, .. } => {
                validate_action_guards(ops, adjacent.take())?
            }
            _ => {}
        }
    }
    Ok(())
}

fn validate_flow(plan: &WidthPlan<'_>) -> Result<(), String> {
    let n = plan.blocks.len();
    let mut incoming = vec![0usize; n];
    for b in &plan.blocks {
        for to in edges(&b.tail) {
            if to >= n {
                return Err(error("source CFG target out of bounds"));
            }
            if !matches!(plan.blocks[to].tail, Tail::Trap) {
                incoming[to] += 1;
            }
        }
    }
    if incoming[plan.entry] != 0 || matches!(plan.blocks[plan.entry].tail, Tail::Trap) {
        return Err(error("entry dead or has predecessor"));
    }
    let mut queue = VecDeque::from([plan.entry]);
    let mut states: Vec<Option<BTreeSet<usize>>> = vec![None; n];
    states[plan.entry] = Some(plan.parameters.iter().copied().collect());
    let mut visited = 0;
    while let Some(id) = queue.pop_front() {
        let mut initialized = states[id]
            .take()
            .ok_or_else(|| error("missing incoming state"))?;
        let block = &plan.blocks[id];
        visited += 1;
        for step in &block.steps {
            if let Step::Assign(ops) = step {
                actions(plan, ops, &mut initialized)?;
            }
        }
        match &block.tail {
            Tail::Return(ops) if actions(plan, ops, &mut initialized)? != plan.result => {
                return Err(error("return word kind mismatch"));
            }
            Tail::Branch { condition, .. }
                if actions(plan, condition, &mut initialized)? != WordKind::Bool =>
            {
                return Err(error("branch condition not bool"));
            }
            _ => {}
        }
        for to in edges(&block.tail) {
            if matches!(plan.blocks[to].tail, Tail::Trap) {
                continue;
            }
            if let Some(state) = &mut states[to] {
                state.retain(|local| initialized.contains(local));
            } else {
                states[to] = Some(initialized.clone());
            }
            incoming[to] = incoming[to]
                .checked_sub(1)
                .ok_or_else(|| error("invalid acyclic edge"))?;
            if incoming[to] == 0 {
                queue.push_back(to);
            }
        }
    }
    if visited
        != plan
            .blocks
            .iter()
            .filter(|b| !matches!(b.tail, Tail::Trap))
            .count()
    {
        return Err(error("cyclic or disconnected non-dead blocks"));
    }
    Ok(())
}

fn source_body<'p>(proof: &'p VerifiedProgram, f: &Function) -> Result<WidthPlan<'p>, String> {
    if f.params.len() > 8
        || !f.total
        || !f.verified
        || f.locals.len() > MAX_LOCALS_AND_SCRATCH
        || f.blocks.is_empty()
        || f.blocks.len() > MAX_BLOCKS
        || f.entry >= f.blocks.len()
        || f.requires
            .iter()
            .any(|p| p.ty != Ty::Bool || p.kind != ExprKind::Bool(true))
    {
        return Err(error("entry outside closed scalar width subset"));
    }
    let function = proof
        .program()
        .functions
        .iter()
        .position(|g| std::ptr::eq(f, g))
        .ok_or_else(|| error("selected width source not in proof"))?;
    let mut formal = BTreeSet::new();
    if f.params
        .iter()
        .any(|&p| f.locals.get(p).is_none_or(|l| l.mutable) || !formal.insert(p))
    {
        return Err(error("invalid selected width formal"));
    }
    let locals = f
        .locals
        .iter()
        .map(|l| word(&l.ty))
        .collect::<Result<Vec<_>, _>>()?;
    let result = word(&f.ret)?;
    let mut p = Planner {
        locals: &locals,
        scratch: 0,
        actions: 0,
    };
    let mut check_ids = BTreeSet::new();
    let mut blocks = vec![];
    for (id, source) in f.blocks.iter().enumerate() {
        let dead = proof.block_unreachable(&f.name, id);
        let mut steps = vec![];
        let mut adjacent = None;
        for (index, statement) in source.statements.iter().enumerate() {
            p.actions = p
                .actions
                .checked_add(1)
                .ok_or_else(|| error("statement overflow"))?;
            if p.actions > MAX_ACTIONS {
                return Err(error("statement budget"));
            }
            match statement {
                Statement::Call { .. } => {
                    return Err(error("direct width calls are separate admission"));
                }
                Statement::Assign {
                    place: Place::Local(local),
                    value,
                } => {
                    let kind = word(&value.ty)?;
                    if locals.get(*local) != Some(&kind) {
                        return Err(error("assignment type differs"));
                    }
                    let mut parts = p.value(value, adjacent.take())?;
                    p.push(
                        &mut parts,
                        Action::Store {
                            local: *local,
                            kind,
                        },
                    )?;
                    steps.push(Step::Assign(parts));
                }
                Statement::Assign { .. } => return Err(error("nonlocal destination unsupported")),
                Statement::Check {
                    id: check,
                    kind,
                    predicate,
                    ..
                } => {
                    if !check_ids.insert(*check) || (!dead && !proof.check_proved(&f.name, *check))
                    {
                        return Err(error("unbound source check"));
                    }
                    let site = GuardSite {
                        block: id,
                        statement: index,
                        id: *check,
                        kind: *kind,
                    };
                    adjacent = Some(Adjacent { site, predicate });
                    steps.push(Step::Checked(site));
                }
            }
        }
        let target = |to: BlockId| {
            if to < f.blocks.len() {
                Ok(to)
            } else {
                Err(error("invalid block target"))
            }
        };
        let tail = match &source.terminator {
            Terminator::Goto(to) => Tail::Jump(target(*to)?),
            Terminator::Branch {
                condition,
                then_block,
                else_block,
            } if condition.ty == Ty::Bool => Tail::Branch {
                condition: p.value(condition, adjacent.take())?,
                yes: target(*then_block)?,
                no: target(*else_block)?,
            },
            Terminator::Return(expr) if expr.ty == f.ret => {
                Tail::Return(p.value(expr, adjacent.take())?)
            }
            Terminator::Unreachable if dead => Tail::Trap,
            _ => return Err(error("unsupported terminator")),
        };
        blocks.push(if dead {
            Block {
                steps: vec![],
                tail: Tail::Trap,
            }
        } else {
            Block { steps, tail }
        });
    }
    let scratch_words = p.scratch;
    if locals
        .len()
        .checked_add(scratch_words)
        .is_none_or(|n| n > MAX_LOCALS_AND_SCRATCH)
    {
        return Err(error("combined frame slot budget"));
    }
    let plan = WidthPlan {
        proof,
        function,
        parameters: f.params.clone(),
        locals,
        scratch_words,
        entry: f.entry,
        result,
        blocks,
    };
    validate_guard_bindings(&plan)?;
    Ok(plan)
}

/// First width-only plan: exact one closed original function. The direct
/// call gate remains separate until the width ABI and assembler have their
/// own independent acceptance. No public/wider code path is created.
pub(super) fn plan_width(proof: &VerifiedProgram) -> Result<WidthPlan<'_>, String> {
    let draft = draft_width_plan(proof)?;
    validate_flow(&draft)?;
    Ok(draft)
}

/// Internal typed body draft for the separate loop CFG planner only.
/// The exact source/check bindings are checked, but CFG definite-init and
/// termination-shape policy have NOT been checked here. A consumer must
/// use the appropriate full plan (scalar acyclic or ranked loop), never
/// emit bytes directly from this draft.
pub(super) fn draft_width_plan(proof: &VerifiedProgram) -> Result<WidthPlan<'_>, String> {
    let [f] = proof.program().functions.as_slice() else {
        return Err(error("exact one function width pilot"));
    };
    if f.name != "main" || !f.params.is_empty() {
        return Err(error("ordinary width pilot requires parameterless main"));
    }
    source_body(proof, f)
}
/// Separate original selected checked scalar body (not the ordinary main gate).
#[cfg(test)]
pub(super) fn plan_selected_width<'p>(
    proof: &'p VerifiedProgram,
    entry: &str,
) -> Result<WidthPlan<'p>, String> {
    let f = rable_mir::freestanding_scalar_entry(proof.program(), entry)?;
    let draft = source_body(proof, f)?;
    validate_flow(&draft)?;
    Ok(draft)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn verify(source: &str) -> Result<VerifiedProgram, String> {
        let parsed = rable_syntax::parse(source).map_err(|e| format!("{e:?}"))?;
        let mir = rable_mir::lower(&parsed).map_err(|e| format!("{e:?}"))?;
        rable_logic::verify(&mir)
            .verified
            .ok_or_else(|| "original proof unavailable".into())
    }
    fn all_actions(plan: &WidthPlan<'_>) -> Vec<Action> {
        plan.blocks
            .iter()
            .flat_map(|b| {
                let mut out = b
                    .steps
                    .iter()
                    .filter_map(|s| match s {
                        Step::Assign(a) => Some(a.as_slice()),
                        _ => None,
                    })
                    .flatten()
                    .copied()
                    .collect::<Vec<_>>();
                match &b.tail {
                    Tail::Branch { condition, .. } | Tail::Return(condition) => {
                        out.extend(condition)
                    }
                    _ => {}
                }
                out
            })
            .collect()
    }
    #[test]
    fn exact_typed_checked_arithmetic_and_literal_words_all_eight_widths() {
        for ty in ["i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64"] {
            let source = format!(
                "#[verified] #[total] fn main()->{ty} ensures{{result==42}}{{let a:{ty}=6;let b:{ty}=7;return a*b;}}"
            );
            let proof = verify(&source).unwrap();
            let p = plan_width(&proof).unwrap();
            assert!(std::ptr::eq(p.proof, &proof));
            assert!(p.scratch_words > 0);
            let actions = all_actions(&p);
            let guard = actions
                .iter()
                .find_map(|op| match op {
                    Action::Arithmetic {
                        op: BinOp::Mul,
                        kind,
                        lhs: _,
                        guard,
                    } if *kind == p.result => Some(*guard),
                    _ => None,
                })
                .unwrap();
            assert_eq!(guard.kind, CheckKind::Overflow);
            assert!(proof.check_proved("main", guard.id));
        }
    }
    #[test]
    fn signed_and_unsigned_shift_division_comparison_cast_and_complement() {
        let cases = [
            (
                "#[verified] #[total] fn main()->i8 ensures{result==-4}{let a:i8=-8;let c:u64=1;return a>>c;}",
                BinOp::Shr,
                CheckKind::Shift,
            ),
            (
                "#[verified] #[total] fn main()->u8 ensures{result==0}{let a:u8=128;let c:u64=1;return a<<c;}",
                BinOp::Shl,
                CheckKind::Shift,
            ),
            (
                "#[verified] #[total] fn main()->i16 ensures{result==-2}{let a:i16=-7;let b:i16=3;return a/b;}",
                BinOp::Div,
                CheckKind::Division,
            ),
            (
                "#[verified] #[total] fn main()->i32 ensures{result==-1}{let a:i32=-7;let b:i32=3;return a%b;}",
                BinOp::Rem,
                CheckKind::Division,
            ),
        ];
        for (source, expected, check) in cases {
            let proof = verify(source).unwrap();
            let p = plan_width(&proof).unwrap();
            let ops = all_actions(&p);
            assert!(ops.iter().any(|a| match a {
                Action::Arithmetic { op, guard, .. } => *op == expected && guard.kind == check,
                Action::Finite {
                    op,
                    shift_guard: Some(guard),
                    ..
                } => *op == expected && guard.kind == check,
                _ => false,
            }));
        }
        let p=verify("#[verified] #[total] fn main()->i16 ensures{result==-1}{let a:i8=0;let b:i8=~a;return cast::<i16>(b);}").unwrap();
        let width = plan_width(&p).unwrap();
        let ops = all_actions(&width);
        assert!(ops.iter().any(|a| matches!(
            a,
            Action::FiniteNot {
                kind: WordKind::Integer {
                    width: Width::W8,
                    sign: Signedness::Signed
                }
            }
        )));
        assert!(ops.iter().any(|a|matches!(a,Action::CheckedCast{from:WordKind::Integer{width:Width::W8,..},to:WordKind::Integer{width:Width::W16,..},guard} if guard.kind==CheckKind::Overflow)));
        for source in [
            "#[verified] #[total] fn main()->bool ensures{result==true}{let a:i8=-1;let b:i8=1;return a<b;}",
            "#[verified] #[total] fn main()->bool ensures{result==true}{let a:u64=18446744073709551615;let b:u64=1;return a>b;}",
        ] {
            let p = verify(source).unwrap();
            assert!(
                all_actions(&plan_width(&p).unwrap())
                    .iter()
                    .any(|a| matches!(a, Action::Compare { .. }))
            );
        }
    }
    #[test]
    fn proved_other_check_cannot_authorize_checked_width_operation() {
        let p =
            verify("#[verified] #[total] fn main()->u8 ensures{result==3}{let a:u8=1;return a+2;}")
                .unwrap();
        let mut mir = p.program().clone();
        let check = mir.functions[0]
            .blocks
            .iter_mut()
            .flat_map(|b| &mut b.statements)
            .find(|s| {
                matches!(
                    s,
                    Statement::Check {
                        kind: CheckKind::Overflow,
                        ..
                    }
                )
            })
            .unwrap();
        let Statement::Check { kind, .. } = check else {
            unreachable!()
        };
        *kind = CheckKind::Assertion;
        // A detached source check cannot use the original proof. Even if
        // an independently reverified graph accepts the mathematically
        // identical predicate as an assertion, the width route refuses
        // replacing the exact operation CheckKind.
        assert_ne!(&mir, p.program());
        if let Some(new) = rable_logic::verify(&mir).verified {
            assert!(plan_width(&new).is_err());
        }
        assert!(plan_width(&p).is_ok());
    }
    #[test]
    fn undefined_width_arithmetic_never_issues_original_proof() {
        for source in [
            "#[verified] #[total] fn main()->u8 ensures{result==0}{let a:u8=255;return a+1;}",
            "#[verified] #[total] fn main()->i8 ensures{result==0}{let a:i8=-128;let b:i8=-1;return a/b;}",
            "#[verified] #[total] fn main()->i8 ensures{result==0}{let a:i8=-128;let b:i8=-1;return a%b;}",
            "#[verified] #[total] fn main()->u8 ensures{result==0}{let a:u8=1;let c:u64=8;return a<<c;}",
            "#[verified] #[total] fn main()->u8 ensures{result==255}{let a:i8=-1;return cast::<u8>(a);}",
        ] {
            assert!(
                verify(source).is_err(),
                "undefined source verified: {source}"
            );
        }
    }
    #[test]
    fn extreme_words_are_canonical_full_lanes_without_host_arithmetic_substitution() {
        for (ty, value, bits) in [
            ("i8", "-128", 0xffff_ffff_ffff_ff80u64),
            ("i16", "-32768", 0xffff_ffff_ffff_8000),
            ("i32", "-2147483648", 0xffff_ffff_8000_0000),
            ("i64", "-9223372036854775808", 0x8000_0000_0000_0000),
            ("u8", "255", 255),
            ("u16", "65535", 65_535),
            ("u32", "4294967295", 0xffff_ffff),
            ("u64", "18446744073709551615", u64::MAX),
        ] {
            let source = format!(
                "#[verified] #[total] fn main()->{ty} ensures{{result=={value}}}{{return {value};}}"
            );
            let proof = verify(&source).unwrap();
            let p = plan_width(&proof).unwrap();
            assert!(
                all_actions(&p).contains(&Action::Immediate {
                    kind: p.result,
                    bits
                }),
                "{source}"
            );
        }
    }

    #[test]
    fn unrelated_predicate_with_same_number_does_not_authorize_operation() {
        let p =
            verify("#[verified] #[total] fn main()->u8 ensures{result==3}{let a:u8=1;return a+2;}")
                .unwrap();
        let mut mir = p.program().clone();
        let check = mir.functions[0]
            .blocks
            .iter_mut()
            .flat_map(|b| &mut b.statements)
            .find(|s| {
                matches!(
                    s,
                    Statement::Check {
                        kind: CheckKind::Overflow,
                        ..
                    }
                )
            })
            .unwrap();
        let Statement::Check { predicate, .. } = check else {
            unreachable!()
        };
        *predicate = Expr {
            ty: Ty::Bool,
            kind: ExprKind::Bool(true),
        };
        assert_ne!(&mir, p.program());
        if let Some(new) = rable_logic::verify(&mir).verified {
            assert!(plan_width(&new).is_err());
        }
        assert!(plan_width(&p).is_ok());
    }
    #[test]
    fn exact_plan_guard_site_rebinding_rejects_changed_statement_identity() {
        let proof =
            verify("#[verified] #[total] fn main()->u8 ensures{result==3}{let a:u8=1;return a+2;}")
                .unwrap();
        let mut p = plan_width(&proof).unwrap();
        assert!(validate_guard_bindings(&p).is_ok());
        let guard = p
            .blocks
            .iter_mut()
            .flat_map(|b| &mut b.steps)
            .filter_map(|s| match s {
                Step::Assign(a) => Some(a),
                _ => None,
            })
            .flatten()
            .find_map(|op| match op {
                Action::Arithmetic { guard, .. } => Some(guard),
                _ => None,
            })
            .unwrap();
        guard.statement += 1;
        assert!(validate_guard_bindings(&p).is_err());
    }

    #[test]
    fn selected_width_still_requires_acyclic_plan_after_loop_integration() {
        let selected = verify("#[verified] #[total] fn selected()->u64 ensures{result==3}{let mut x:u64=0;while x<3 invariant{x<=3} decreases{3-x}{x=x+1;}return x;}").unwrap();
        assert!(plan_selected_width(&selected, "selected").is_err());
    }
}
