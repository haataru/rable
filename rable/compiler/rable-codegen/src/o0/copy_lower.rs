//! Private source-only planner for fixed Copy records and arrays. All
//! executable regions are whole canonical scalar lanes. No raw cells,
//! pointers, allocation, aggregate calls, dynamic indices, or public gate.
#[cfg(any(test, feature = "own-o0-experimental"))]
use super::copy_abi::SelectedLocals;
use super::copy_abi::{CopyFrame, CopyRegion, CopyShape, Projection};
use super::width_lower::{Action, GuardSite, plan_projection_free_scalar};
use super::word_width::{MathValue, WordKind};
use rable_logic::VerifiedProgram;
use rable_mir::{
    BinOp, BlockId, CheckKind, Expr, ExprKind, Function, Place, Statement, Terminator, Ty,
};
use std::collections::{BTreeSet, VecDeque};

pub(super) mod dynamic;
#[cfg(any(test, feature = "own-o0-experimental"))]
pub(super) mod selected;

const MAX_BLOCKS: usize = 256;
const MAX_NODES: usize = 16384;
const MAX_DEPTH: usize = 64;

fn error(why: &str) -> String {
    format!("private fixed Copy O0 plan: {why}")
}

/// Region refers to an exact source root, not an address that can be
/// fabricated from equal byte width. Offsets are full logical frame words.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum ProjectionStep {
    Field(usize),
    Element(usize),
}

#[derive(Clone, Debug)]
pub(super) struct Region<'p> {
    pub(super) local: usize,
    pub(super) first_word: usize,
    pub(super) shape: CopyShape<'p>,
    pub(super) path: Vec<ProjectionStep>,
    /// A partial write requires an already initialized whole source root,
    /// even when the projection has zero words or coincides in extent.
    pub(super) whole: bool,
}
impl<'p> Region<'p> {
    fn project(&self, p: Projection<'p>, step: ProjectionStep) -> Result<Self, String> {
        let first_word = self
            .first_word
            .checked_add(p.offset)
            .ok_or_else(|| error("projection offset overflow"))?;
        if p.offset
            .checked_add(p.shape.word_count())
            .is_none_or(|end| end > self.shape.word_count())
        {
            return Err(error("projection exceeds exact source region"));
        }
        let mut path = self.path.clone();
        path.push(step);
        Ok(Self {
            local: self.local,
            first_word,
            shape: p.shape,
            path,
            whole: false,
        })
    }
    fn field(&self, index: usize) -> Result<Self, String> {
        self.project(self.shape.field(index)?, ProjectionStep::Field(index))
    }
    fn element(&self, index: usize) -> Result<Self, String> {
        self.project(self.shape.element(index)?, ProjectionStep::Element(index))
    }
}

/// Every assignment first fills a separate stage, in original MIR order;
/// only the completed stage is copied to the destination. Source word
/// identity and non-overlap remain explicit even for self-assignment.
#[derive(Debug)]
pub(super) enum Fill<'p> {
    Copy {
        to: usize,
        from: Region<'p>,
    },
    Immediate {
        to: usize,
        kind: WordKind,
        bits: u64,
    },
    Scalar {
        to: usize,
        kind: WordKind,
        ops: Vec<Action>,
    },
}
#[derive(Debug)]
pub(super) struct Stage<'p> {
    pub(super) shape: CopyShape<'p>,
    pub(super) fills: Vec<Fill<'p>>,
    /// Exact source bound checks consumed by (only constant) projections.
    pub(super) bounds: Vec<GuardSite>,
    /// Array len has no payload read, but its source local must still be
    /// definitely initialized, including an empty array root.
    pub(super) len_roots: Vec<usize>,
}
#[derive(Debug)]
pub(super) enum CopyStep<'p> {
    Check(GuardSite),
    Assign {
        destination: Region<'p>,
        value: Stage<'p>,
        destination_bound: Option<GuardSite>,
    },
}
#[derive(Debug)]
pub(super) enum CopyTail<'p> {
    Jump(BlockId),
    Branch {
        condition: Stage<'p>,
        yes: BlockId,
        no: BlockId,
    },
    Return(Stage<'p>),
    Trap,
}
#[derive(Debug)]
pub(super) struct CopyBlock<'p> {
    pub(super) steps: Vec<CopyStep<'p>>,
    pub(super) tail: CopyTail<'p>,
}
#[derive(Debug)]
pub(super) struct CopyPlan<'p> {
    pub(super) proof: &'p VerifiedProgram,
    pub(super) frame: CopyFrame<'p>,
    pub(super) entry: BlockId,
    pub(super) blocks: Vec<CopyBlock<'p>>,
    /// Scratch bank zero begins at `frame.local_words()`. Fill offsets
    /// are relative to the stage; scalar-action scratch starts AFTER it.
    pub(super) stage_words: usize,
    pub(super) scalar_words: usize,
}

#[derive(Clone, Copy)]
pub(super) struct Adjacent<'p> {
    pub(super) site: GuardSite,
    pub(super) predicate: &'p Expr,
}

fn bool_binary(op: BinOp, a: Expr, b: Expr) -> Expr {
    Expr {
        ty: Ty::Bool,
        kind: ExprKind::Binary(op, Box::new(a), Box::new(b)),
    }
}
pub(super) fn fixed_index(
    index: &Expr,
    shape: &CopyShape<'_>,
    guard: &mut Option<Adjacent<'_>>,
) -> Result<(usize, GuardSite), String> {
    let Ty::Array(_, len) = shape.ty() else {
        return Err(error("index base is not exact array type"));
    };
    if !matches!(index.ty, Ty::I64 | Ty::U64) {
        return Err(error("unsupported index type"));
    }
    let ExprKind::Int(n) = index.kind else {
        return Err(error("dynamic index requires a separate guarded route"));
    };
    let i = usize::try_from(n)
        .ok()
        .filter(|i| i < len)
        .ok_or_else(|| error("constant index outside exact array extent"))?;
    let lit = |n| Expr {
        ty: index.ty.clone(),
        kind: ExprKind::Int(n),
    };
    let predicate = bool_binary(
        BinOp::And,
        bool_binary(BinOp::Ge, index.clone(), lit(0)),
        bool_binary(BinOp::Lt, index.clone(), lit(*len as i128)),
    );
    let Some(check) = guard.take() else {
        return Err(error("constant index lacks adjacent source Bounds check"));
    };
    if check.site.kind != CheckKind::Bounds || *check.predicate != predicate {
        return Err(error("constant index's exact Bounds predicate differs"));
    }
    Ok((i, check.site))
}

trait LogicalLocals<'p> {
    fn local(&self, id: usize) -> Result<&CopyRegion<'p>, String>;
}
impl<'p> LogicalLocals<'p> for CopyFrame<'p> {
    fn local(&self, id: usize) -> Result<&CopyRegion<'p>, String> {
        self.local(id)
    }
}
#[cfg(any(test, feature = "own-o0-experimental"))]
impl<'p> LogicalLocals<'p> for SelectedLocals<'p> {
    fn local(&self, id: usize) -> Result<&CopyRegion<'p>, String> {
        self.local(id)
    }
}
struct Planner<'p, L = CopyFrame<'p>> {
    source: &'p Function,
    locals: L,
    stage_words: usize,
    scalar_words: usize,
    nodes: usize,
}
impl<'p, L: LogicalLocals<'p>> Planner<'p, L> {
    fn budget(&mut self, depth: usize) -> Result<(), String> {
        self.nodes = self
            .nodes
            .checked_add(1)
            .ok_or_else(|| error("node count overflow"))?;
        if self.nodes > MAX_NODES || depth > MAX_DEPTH {
            return Err(error("Copy plan node/depth budget"));
        }
        Ok(())
    }
    fn local(&self, id: usize) -> Result<Region<'p>, String> {
        let r = self.locals.local(id)?;
        Ok(Region {
            local: id,
            first_word: r.first_word(),
            shape: r.shape().clone(),
            path: vec![],
            whole: true,
        })
    }
    fn field_path(&self, local: usize, path: &[usize]) -> Result<Region<'p>, String> {
        if path.is_empty() || path.len() > MAX_DEPTH {
            return Err(error("invalid static field path"));
        }
        let mut r = self.local(local)?;
        for &field in path {
            r = r.field(field)?;
        }
        Ok(r)
    }
    fn place(
        &self,
        place: &Place,
        adjacent: &mut Option<Adjacent<'p>>,
    ) -> Result<(Region<'p>, Option<GuardSite>), String> {
        let region = match place {
            Place::Local(local) => self.local(*local)?,
            Place::Field { local, path } => self.field_path(*local, path)?,
            Place::Index { local, index } => {
                let base = self.local(*local)?;
                let (i, bound) = fixed_index(index, &base.shape, adjacent)?;
                return Ok((base.element(i)?, Some(bound)));
            }
            Place::FieldIndex { local, path, index } => {
                let base = self.field_path(*local, path)?;
                let (i, bound) = fixed_index(index, &base.shape, adjacent)?;
                return Ok((base.element(i)?, Some(bound)));
            }
            _ => return Err(error("dereference or indirect place unsupported")),
        };
        Ok((region, None))
    }
    /// Intentionally only materialized local-root projections. Evaluating
    /// an unmaterialized constructor then dropping its other values is not
    /// equivalent to skipping them. MIR normally snapshots these first.
    fn projection(
        &mut self,
        expr: &'p Expr,
        depth: usize,
        adjacent: &mut Option<Adjacent<'p>>,
        bounds: &mut Vec<GuardSite>,
    ) -> Result<Region<'p>, String> {
        self.budget(depth)?;
        let r = match &expr.kind {
            ExprKind::Local(id) => self.local(*id)?,
            ExprKind::Field(base, index) => self
                .projection(base, depth + 1, adjacent, bounds)?
                .field(*index)?,
            ExprKind::Index(base, index) => {
                let base = self.projection(base, depth + 1, adjacent, bounds)?;
                let (i, site) = fixed_index(index, &base.shape, adjacent)?;
                bounds.push(site);
                base.element(i)?
            }
            _ => return Err(error("projection requires exact materialized local root")),
        };
        if r.shape.ty() != &expr.ty {
            return Err(error(
                "projected nominal type differs from original expression",
            ));
        }
        Ok(r)
    }
    fn fill(
        &mut self,
        expr: &'p Expr,
        to: usize,
        depth: usize,
        adjacent: &mut Option<Adjacent<'p>>,
        stage: &mut Stage<'p>,
    ) -> Result<(), String> {
        self.budget(depth)?;
        let shape = CopyShape::new(&expr.ty)?;
        let end = to
            .checked_add(shape.word_count())
            .ok_or_else(|| error("stage extent overflow"))?;
        if stage.shape.lanes().get(to..end) != Some(shape.lanes()) {
            return Err(error("stage projection leaf kinds differ"));
        }
        match &expr.kind {
            ExprKind::Local(_) | ExprKind::Field(..) | ExprKind::Index(..) => {
                let from = self.projection(expr, depth + 1, adjacent, &mut stage.bounds)?;
                stage.fills.push(Fill::Copy { to, from });
            }
            ExprKind::Record(values) => {
                let Ty::Record { fields, .. } = shape.ty() else {
                    return Err(error("record constructor lacks exact nominal type"));
                };
                if values.len() != fields.len() {
                    return Err(error("record constructor field count differs"));
                }
                for (i, value) in values.iter().enumerate() {
                    let p = shape.field(i)?;
                    if &value.ty != p.shape.ty() {
                        return Err(error("record constructor field nominal type differs"));
                    }
                    self.fill(value, to + p.offset, depth + 1, &mut None, stage)?;
                }
            }
            ExprKind::Array(values) => {
                let Ty::Array(_, len) = shape.ty() else {
                    return Err(error("array constructor has non-array type"));
                };
                if values.len() != *len {
                    return Err(error("array constructor length differs"));
                }
                for (i, value) in values.iter().enumerate() {
                    let p = shape.element(i)?;
                    if &value.ty != p.shape.ty() {
                        return Err(error("array constructor element nominal type differs"));
                    }
                    self.fill(value, to + p.offset, depth + 1, &mut None, stage)?;
                }
            }
            ExprKind::Len(base) => {
                let from = self.projection(base, depth + 1, adjacent, &mut stage.bounds)?;
                let Ty::Array(_, len) = from.shape.ty() else {
                    return Err(error("length requires fixed array"));
                };
                if expr.ty != Ty::U64 {
                    return Err(error("array length result type differs"));
                }
                let kind = WordKind::from_ty(&expr.ty).map_err(|_| error("invalid len word"))?;
                stage.len_roots.push(from.local);
                stage.fills.push(Fill::Immediate {
                    to,
                    kind,
                    bits: *len as u64,
                });
            }
            ExprKind::Int(n) => {
                let kind =
                    WordKind::from_ty(&expr.ty).map_err(|_| error("invalid integer leaf"))?;
                let bits = kind
                    .encode(MathValue::Integer(*n))
                    .map_err(|_| error("integer leaf outside declared type"))?;
                stage.fills.push(Fill::Immediate { to, kind, bits });
            }
            ExprKind::Bool(b) if expr.ty == Ty::Bool => stage.fills.push(Fill::Immediate {
                to,
                kind: WordKind::Bool,
                bits: u64::from(*b),
            }),
            ExprKind::Binary(..) | ExprKind::Unary(..) | ExprKind::Cast(..) => {
                let kind =
                    WordKind::from_ty(&expr.ty).map_err(|_| error("non-scalar arithmetic"))?;
                let (ops, words) = plan_projection_free_scalar(
                    self.source,
                    expr,
                    adjacent.take().map(|g| (g.site, g.predicate)),
                )?;
                self.scalar_words = self.scalar_words.max(words);
                self.nodes = self
                    .nodes
                    .checked_add(ops.len())
                    .ok_or_else(|| error("scalar action count overflow"))?;
                if self.nodes > MAX_NODES {
                    return Err(error("Copy plan action budget"));
                }
                stage.fills.push(Fill::Scalar { to, kind, ops });
            }
            _ => return Err(error("unsupported executable aggregate expression")),
        }
        Ok(())
    }
    fn value(
        &mut self,
        expr: &'p Expr,
        mut adjacent: Option<Adjacent<'p>>,
    ) -> Result<Stage<'p>, String> {
        let shape = CopyShape::new(&expr.ty)?;
        self.stage_words = self.stage_words.max(shape.word_count());
        let mut stage = Stage {
            shape,
            fills: vec![],
            bounds: vec![],
            len_roots: vec![],
        };
        self.fill(expr, 0, 0, &mut adjacent, &mut stage)?;
        Ok(stage)
    }
}

fn rebind_region<'p>(frame: &impl LogicalLocals<'p>, region: &Region<'_>) -> Result<(), String> {
    let mut actual = frame.local(region.local)?.clone();
    for &step in &region.path {
        actual = match step {
            ProjectionStep::Field(index) => actual.field(index)?,
            ProjectionStep::Element(index) => actual.element(index)?,
        };
    }
    if actual.first_word() != region.first_word
        || actual.shape().ty() != region.shape.ty()
        || actual.shape().lanes() != region.shape.lanes()
        || region.whole != region.path.is_empty()
    {
        return Err(error("region not exact original nominal projection"));
    }
    Ok(())
}
// Independently validate the planned stage coverage, source initialization,
// and every scalar local read. Each leaf is initialized exactly once before
// commit; no prezero can fabricate a missing initializer. Scalar actions
// came from the exact existing width planner with retained guard sites.
fn validate_stage_banks<'p>(
    frame: &impl LogicalLocals<'p>,
    stage_words: usize,
    scalar_words: usize,
    stage: &Stage<'_>,
    initialized: &BTreeSet<usize>,
) -> Result<(), String> {
    let mut filled = vec![false; stage.shape.word_count()];
    let read = |id| {
        if initialized.contains(&id) {
            Ok(())
        } else {
            Err(error("source root not definitely initialized"))
        }
    };
    for &id in &stage.len_roots {
        read(id)?;
    }
    for fill in &stage.fills {
        let (to, kinds) = match fill {
            Fill::Copy { to, from } => {
                read(from.local)?;
                rebind_region(frame, from)?;
                (*to, from.shape.lanes().to_vec())
            }
            Fill::Immediate { to, kind, bits } => {
                if !kind.canonical(*bits) {
                    return Err(error("noncanonical staged immediate"));
                }
                (*to, vec![*kind])
            }
            Fill::Scalar { to, kind, ops } => {
                for op in ops {
                    match op {
                        Action::Local { local, kind } => {
                            read(*local)?;
                            if frame.local(*local)?.shape().lanes() != [*kind].as_slice()
                                || WordKind::from_ty(frame.local(*local)?.shape().ty()).ok()
                                    != Some(*kind)
                            {
                                return Err(error("scalar action read not exact scalar local"));
                            }
                        }
                        Action::Spill { scratch, .. }
                        | Action::Arithmetic { lhs: scratch, .. }
                        | Action::Finite { lhs: scratch, .. }
                        | Action::Compare { lhs: scratch, .. }
                            if *scratch >= scalar_words =>
                        {
                            return Err(error("scalar scratch outside separate bank"));
                        }
                        Action::Store { .. } => {
                            return Err(error("RHS scalar action would mutate source"));
                        }
                        _ => {}
                    }
                }
                (*to, vec![*kind])
            }
        };
        let end = to
            .checked_add(kinds.len())
            .ok_or_else(|| error("stage range overflow"))?;
        if stage.shape.lanes().get(to..end) != Some(kinds.as_slice()) {
            return Err(error("staged write type differs"));
        }
        for lane in filled
            .get_mut(to..end)
            .ok_or_else(|| error("stage range outside shape"))?
        {
            if *lane {
                return Err(error("stage writes same lane twice"));
            }
            *lane = true;
        }
    }
    if filled.iter().any(|b| !b) || filled.len() > stage_words {
        return Err(error("incomplete stage initialization"));
    }
    Ok(())
}

fn validate_stage(
    plan: &CopyPlan<'_>,
    stage: &Stage<'_>,
    initialized: &BTreeSet<usize>,
) -> Result<(), String> {
    validate_stage_banks(
        &plan.frame,
        plan.stage_words,
        plan.scalar_words,
        stage,
        initialized,
    )
}
fn guard_sites(stage: &Stage<'_>) -> Vec<GuardSite> {
    let mut guards = stage.bounds.clone();
    for fill in &stage.fills {
        if let Fill::Scalar { ops, .. } = fill {
            for action in ops {
                match action {
                    Action::Arithmetic { guard, .. }
                    | Action::CheckedNeg { guard, .. }
                    | Action::CheckedCast { guard, .. }
                    | Action::Finite {
                        shift_guard: Some(guard),
                        ..
                    } => guards.push(*guard),
                    _ => {}
                }
            }
        }
    }
    guards
}

fn rebind_sites(plan: &CopyPlan<'_>) -> Result<(), String> {
    let source = &plan.proof.program().functions[0];
    if !std::ptr::eq(source, plan.frame.source())
        || source.entry != plan.entry
        || source.blocks.len() != plan.blocks.len()
        || plan.stage_words.checked_add(plan.scalar_words) != Some(plan.frame.scratch_words())
    {
        return Err(error("frame/CFG differs from retained original proof"));
    }
    let check_guard = |guards: Vec<GuardSite>, adjacent: Option<GuardSite>| {
        if guards.len() > 1 || guards.first().is_some_and(|g| Some(*g) != adjacent) {
            Err(error(
                "operation guard not exact adjacent original source check",
            ))
        } else {
            Ok(())
        }
    };
    for (id, (original, planned)) in source.blocks.iter().zip(&plan.blocks).enumerate() {
        if plan.proof.block_unreachable("main", id) {
            if !planned.steps.is_empty() || !matches!(planned.tail, CopyTail::Trap) {
                return Err(error("source dead block not exact trap"));
            }
            continue;
        }
        if original.statements.len() != planned.steps.len() {
            return Err(error("planned statement count differs from source"));
        }
        let mut adjacent = None;
        for (index, (src, step)) in original.statements.iter().zip(&planned.steps).enumerate() {
            match (src, step) {
                (
                    Statement::Check {
                        id: check, kind, ..
                    },
                    CopyStep::Check(site),
                ) if site.block == id
                    && site.statement == index
                    && site.id == *check
                    && site.kind == *kind
                    && plan.proof.check_proved("main", *check) =>
                {
                    adjacent = Some(*site)
                }
                (
                    Statement::Assign {
                        value: original_value,
                        ..
                    },
                    CopyStep::Assign {
                        value,
                        destination_bound,
                        ..
                    },
                ) if &original_value.ty == value.shape.ty() => {
                    let mut sites = guard_sites(value);
                    if let Some(site) = destination_bound {
                        sites.push(*site);
                    }
                    check_guard(sites, adjacent.take())?;
                }
                _ => return Err(error("planned source statement/check identity differs")),
            }
        }
        match (&original.terminator, &planned.tail) {
            (Terminator::Goto(to), CopyTail::Jump(actual)) if to == actual => {}
            (
                Terminator::Branch {
                    then_block,
                    else_block,
                    ..
                },
                CopyTail::Branch { condition, yes, no },
            ) if then_block == yes && else_block == no => {
                check_guard(guard_sites(condition), adjacent.take())?
            }
            (Terminator::Return(original), CopyTail::Return(value))
                if &original.ty == value.shape.ty() =>
            {
                check_guard(guard_sites(value), adjacent.take())?
            }
            _ => return Err(error("planned terminator differs from source")),
        }
    }
    Ok(())
}
fn edges(tail: &CopyTail<'_>) -> Vec<usize> {
    match tail {
        CopyTail::Jump(to) => vec![*to],
        CopyTail::Branch { yes, no, .. } if yes == no => vec![*yes],
        CopyTail::Branch { yes, no, .. } => vec![*yes, *no],
        CopyTail::Return(_) | CopyTail::Trap => vec![],
    }
}
fn validate_flow(plan: &CopyPlan<'_>) -> Result<(), String> {
    let n = plan.blocks.len();
    let mut incoming = vec![0usize; n];
    for block in &plan.blocks {
        for to in edges(&block.tail) {
            if to >= n {
                return Err(error("invalid source CFG target"));
            }
            if !matches!(plan.blocks[to].tail, CopyTail::Trap) {
                incoming[to] += 1;
            }
        }
    }
    if incoming[plan.entry] != 0 || matches!(plan.blocks[plan.entry].tail, CopyTail::Trap) {
        return Err(error("invalid entry"));
    }
    let mut queue = VecDeque::from([plan.entry]);
    let mut states = vec![None; n];
    states[plan.entry] = Some(BTreeSet::new());
    let mut visited = 0;
    while let Some(id) = queue.pop_front() {
        let mut state = states[id]
            .take()
            .ok_or_else(|| error("missing incoming initialization state"))?;
        let block = &plan.blocks[id];
        visited += 1;
        for step in &block.steps {
            if let CopyStep::Assign {
                destination, value, ..
            } = step
            {
                validate_stage(plan, value, &state)?;
                rebind_region(&plan.frame, destination)?;
                if destination.shape.ty() != value.shape.ty() {
                    return Err(error("exact nominal assignment type differs"));
                }
                let root = plan.frame.local(destination.local)?;
                if destination.whole {
                    if destination.first_word != root.first_word()
                        || destination.shape.ty() != root.shape().ty()
                    {
                        return Err(error("full assignment must target original root"));
                    }
                    state.insert(destination.local);
                } else if !state.contains(&destination.local) {
                    return Err(error("partial write before complete root initialization"));
                }
            }
        }
        match &block.tail {
            CopyTail::Return(v) => {
                validate_stage(plan, v, &state)?;
                if WordKind::from_ty(v.shape.ty()).ok() != Some(plan.frame.result()) {
                    return Err(error("return must retain scalar type"));
                }
            }
            CopyTail::Branch { condition, .. } => {
                validate_stage(plan, condition, &state)?;
                if condition.shape.ty() != &Ty::Bool {
                    return Err(error("branch must retain Bool"));
                }
            }
            CopyTail::Jump(_) => {}
            CopyTail::Trap => return Err(error("proof-dead block cannot be entered")),
        }
        for to in edges(&block.tail) {
            if matches!(plan.blocks[to].tail, CopyTail::Trap) {
                continue;
            }
            if let Some(s) = &mut states[to] {
                s.retain(|local| state.contains(local));
            } else {
                states[to] = Some(state.clone());
            }
            incoming[to] = incoming[to]
                .checked_sub(1)
                .ok_or_else(|| error("invalid CFG predecessor"))?;
            if incoming[to] == 0 {
                queue.push_back(to);
            }
        }
    }
    if visited
        != plan
            .blocks
            .iter()
            .filter(|b| !matches!(b.tail, CopyTail::Trap))
            .count()
    {
        return Err(error("cyclic or disconnected live Copy CFG"));
    }
    Ok(())
}

pub(super) fn plan_copy(proof: &VerifiedProgram) -> Result<CopyPlan<'_>, String> {
    let [source] = proof.program().functions.as_slice() else {
        return Err(error("closed single main required"));
    };
    if source.blocks.len() > MAX_BLOCKS
        || !source
            .locals
            .iter()
            .any(|local| matches!(local.ty, Ty::Array(..) | Ty::Record { .. }))
    {
        return Err(error("closed aggregate-local subset required"));
    }
    let mut p = Planner {
        source,
        locals: CopyFrame::from_proof(proof, 0, 0)?,
        stage_words: 0,
        scalar_words: 0,
        nodes: 0,
    };
    let mut blocks = Vec::new();
    let mut ids = BTreeSet::new();
    for (id, block) in source.blocks.iter().enumerate() {
        let dead = proof.block_unreachable("main", id);
        let mut steps = Vec::new();
        let mut adjacent = None;
        for (index, statement) in block.statements.iter().enumerate() {
            p.budget(0)?;
            match statement {
                Statement::Call { .. } => return Err(error("aggregate calls not admitted")),
                Statement::Check {
                    id: check,
                    kind,
                    predicate,
                    ..
                } => {
                    if !ids.insert(*check)
                        || (!dead && !proof.check_proved("main", *check))
                        || predicate.ty != Ty::Bool
                    {
                        return Err(error("source check is not independently proved"));
                    }
                    let site = GuardSite {
                        block: id,
                        statement: index,
                        id: *check,
                        kind: *kind,
                    };
                    adjacent = Some(Adjacent { site, predicate });
                    if !dead {
                        steps.push(CopyStep::Check(site));
                    }
                }
                Statement::Assign { place, value } => {
                    // Even dead stored source statements must have supported
                    // exact shape; their checks are not machine evidence.
                    let mut guard = adjacent.take();
                    let (destination, destination_bound) = p.place(place, &mut guard)?;
                    let value = p.value(value, guard)?;
                    if destination.shape.ty() != value.shape.ty() {
                        return Err(error("assignment changes nominal type"));
                    }
                    if !dead {
                        steps.push(CopyStep::Assign {
                            destination,
                            value,
                            destination_bound,
                        });
                    }
                }
            }
        }
        let tail = match &block.terminator {
            Terminator::Goto(to) if *to < source.blocks.len() => CopyTail::Jump(*to),
            Terminator::Branch {
                condition,
                then_block,
                else_block,
            } if *then_block < source.blocks.len() && *else_block < source.blocks.len() => {
                let condition = p.value(condition, adjacent.take())?;
                if condition.shape.ty() != &Ty::Bool {
                    return Err(error("non-Bool source branch"));
                }
                CopyTail::Branch {
                    condition,
                    yes: *then_block,
                    no: *else_block,
                }
            }
            Terminator::Return(value) => {
                let value = p.value(value, adjacent.take())?;
                if value.shape.ty() != &source.ret {
                    return Err(error("source return type differs"));
                }
                CopyTail::Return(value)
            }
            Terminator::Unreachable if dead => CopyTail::Trap,
            _ => return Err(error("unsupported source terminator")),
        };
        blocks.push(CopyBlock {
            steps,
            tail: if dead { CopyTail::Trap } else { tail },
        });
    }
    let scratch = p
        .stage_words
        .checked_add(p.scalar_words)
        .ok_or_else(|| error("separate stage/evaluation banks overflow"))?;
    let frame = CopyFrame::from_proof(proof, 0, scratch)?;
    let plan = CopyPlan {
        proof,
        frame,
        entry: source.entry,
        blocks,
        stage_words: p.stage_words,
        scalar_words: p.scalar_words,
    };
    rebind_sites(&plan)?;
    validate_flow(&plan)?;
    Ok(plan)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn verify(source: &str) -> Result<VerifiedProgram, String> {
        let ast = rable_syntax::parse(source).map_err(|why| format!("{why:?}"))?;
        let mir = rable_mir::lower(&ast).map_err(|why| format!("{why:?}"))?;
        rable_logic::verify(&mir)
            .verified
            .ok_or_else(|| "original proof unavailable".into())
    }

    const RECORD: &str = "struct Inner{x:i16,ok:bool} struct Root{left:Inner,right:Inner} #[verified] #[total] fn main()->i16 ensures{result==42}{let mut r:Root=new Root{left:new Inner{x:42,ok:true},right:new Inner{x:7,ok:false}};let copy:Root=r;r.right=r.left;r.left.x=9;return copy.left.x;}";
    const ARRAY: &str = "#[verified] #[total] fn main()->u64 ensures{result==42}{let mut a:[u64;3]=[1,2,42];let b:[u64;3]=a;a[0]=b[2];return a[0];}";

    #[test]
    fn nominal_record_snapshots_have_complete_disjoint_stage_before_commit() {
        let proof = verify(RECORD).unwrap();
        let plan = plan_copy(&proof).unwrap();
        assert!(std::ptr::eq(plan.proof, &proof));
        assert_eq!(plan.stage_words, 4);
        assert_eq!(
            plan.frame.scratch_words(),
            plan.stage_words + plan.scalar_words
        );
        let mut copied_record = false;
        let mut partial = false;
        for step in plan.blocks.iter().flat_map(|b| &b.steps) {
            if let CopyStep::Assign {
                destination, value, ..
            } = step
            {
                assert_eq!(destination.shape.ty(), value.shape.ty());
                assert!(
                    destination.first_word + destination.shape.word_count()
                        <= plan.frame.local_words()
                );
                if destination.shape.word_count() == 4
                    && value.fills.iter().any(
                        |f| matches!(f, Fill::Copy { from, .. } if from.shape.word_count() == 4),
                    )
                {
                    copied_record = true;
                }
                partial |= !destination.whole;
            }
        }
        assert!(copied_record && partial);
    }

    #[test]
    fn constant_array_read_and_store_keep_exact_bound_and_relative_projection() {
        let proof = verify(ARRAY).unwrap();
        let plan = plan_copy(&proof).unwrap();
        let mut loads = 0;
        let mut stores = 0;
        for step in plan.blocks.iter().flat_map(|b| &b.steps) {
            if let CopyStep::Assign {
                destination,
                value,
                destination_bound,
            } = step
            {
                for &guard in &value.bounds {
                    assert_eq!(guard.kind, CheckKind::Bounds);
                    assert!(proof.check_proved("main", guard.id));
                    loads += 1;
                }
                if let Some(guard) = destination_bound {
                    assert_eq!(guard.kind, CheckKind::Bounds);
                    assert!(proof.check_proved("main", guard.id));
                    assert_eq!(destination.path.last(), Some(&ProjectionStep::Element(0)));
                    stores += 1;
                }
            }
        }
        assert_eq!(stores, 1);
        assert_eq!(loads, 2);
    }

    #[test]
    fn materialized_projection_feeds_exact_checked_scalar_expression() {
        let proof = verify("struct P{a:u16,b:u16} #[verified] #[total] fn main()->u16 ensures{result==42}{let p:P=new P{a:40,b:2};let x:u16=p.a;let y:u16=p.b;return x+y;}").unwrap();
        let plan = plan_copy(&proof).unwrap();
        assert!(plan.scalar_words >= 1);
        assert!(plan.blocks.iter().flat_map(|b| &b.steps).any(|s| match s {
            CopyStep::Assign { value, .. } => value.fills.iter().any(|f| matches!(f, Fill::Scalar { ops, .. } if ops.iter().any(|a| matches!(a, Action::Arithmetic{guard,..} if guard.kind==CheckKind::Overflow && proof.check_proved("main", guard.id))))),
            _ => false,
        }));
    }

    #[test]
    fn empty_array_requires_nominal_initialization_but_no_stage_lane() {
        let proof = verify("#[verified] #[total] fn main()->u64 ensures{result==0}{let a:[u8;0]=[];let b:[u8;0]=a;return b.len();}").unwrap();
        let plan = plan_copy(&proof).unwrap();
        let mut saw_empty = false;
        for step in plan.blocks.iter().flat_map(|b| &b.steps) {
            if let CopyStep::Assign {
                destination, value, ..
            } = step
                && destination.shape.word_count() == 0
            {
                assert_eq!(value.shape.word_count(), 0);
                saw_empty = true;
            }
        }
        assert!(saw_empty);
    }

    #[test]
    fn same_leaf_kind_wrong_nominal_path_and_missing_stage_write_rejected() {
        let proof = verify(RECORD).unwrap();
        let mut p = plan_copy(&proof).unwrap();
        let c = p
            .blocks
            .iter_mut()
            .flat_map(|b| &mut b.steps)
            .find_map(|s| match s {
                CopyStep::Assign { value, .. } if value.shape.word_count() == 4 => Some(value),
                _ => None,
            })
            .unwrap();
        c.fills.pop().unwrap();
        assert!(validate_flow(&p).is_err());
        let mut p = plan_copy(&proof).unwrap();
        let dest = p
            .blocks
            .iter_mut()
            .flat_map(|b| &mut b.steps)
            .find_map(|s| match s {
                CopyStep::Assign { destination, .. }
                    if !destination.whole && destination.shape.word_count() == 2 =>
                {
                    Some(destination)
                }
                _ => None,
            })
            .unwrap();
        // Both Inner fields have the same exact type and lane kinds, but
        // the retained field path still has to rebind to the exact offset.
        dest.path = vec![ProjectionStep::Field(0)];
        assert!(validate_flow(&p).is_err());
    }

    #[test]
    fn detached_bound_site_and_duplicate_stage_lane_do_not_validate() {
        let proof = verify(ARRAY).unwrap();
        let mut plan = plan_copy(&proof).unwrap();
        let guard = plan
            .blocks
            .iter_mut()
            .flat_map(|b| &mut b.steps)
            .find_map(|step| match step {
                CopyStep::Assign {
                    destination_bound: Some(site),
                    ..
                } => Some(site),
                _ => None,
            })
            .unwrap();
        guard.statement += 1;
        assert!(rebind_sites(&plan).is_err());
        let mut plan = plan_copy(&proof).unwrap();
        let value = plan
            .blocks
            .iter_mut()
            .flat_map(|b| &mut b.steps)
            .find_map(|s| match s {
                CopyStep::Assign { value, .. } if value.shape.word_count() == 3 => Some(value),
                _ => None,
            })
            .unwrap();
        value.fills.push(Fill::Immediate {
            to: 0,
            kind: WordKind::from_ty(&Ty::U64).unwrap(),
            bits: 1,
        });
        assert!(validate_flow(&plan).is_err());
    }

    #[test]
    fn nested_record_array_path_retains_field_element_and_complete_record() {
        let proof = verify("struct Cell{x:u16,valid:bool} struct State{cells:[Cell;2],tag:u8} #[verified] #[total] fn main()->u16 ensures{result==42}{let mut s:State=new State{cells:[new Cell{x:7,valid:false},new Cell{x:42,valid:true}],tag:1};s.cells[0]=s.cells[1];return s.cells[0].x;}").unwrap();
        let plan = plan_copy(&proof).unwrap();
        assert_eq!(plan.stage_words, 5);
        assert!(plan.blocks.iter().flat_map(|b| &b.steps).any(|s| matches!(s, CopyStep::Assign { destination, destination_bound: Some(_), .. } if destination.path == [ProjectionStep::Field(0),ProjectionStep::Element(0)] && destination.shape.word_count()==2)));
    }
    #[test]
    fn no_dynamic_indices_even_when_proved_and_no_plain_scalar_fallback() {
        let p = verify("#[verified] #[total] fn main()->u8 ensures{result==42}{let a:[u8;2]=[7,42];let i:u64=1;return a[i];}").unwrap();
        assert!(plan_copy(&p).is_err());
        let p =
            verify("#[verified] #[total] fn main()->u64 ensures{result==42}{return 42;}").unwrap();
        assert!(plan_copy(&p).is_err());
    }
}
