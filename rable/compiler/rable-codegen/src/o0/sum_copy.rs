//! Private one-function acyclic nominal tags and scalar-payload sums. No changes to
//! existing Copy, scalar, external/aggregate ABI or default route selection.
use super::{
    asm::{Assembler, Condition, FrameLayout, Label, Register},
    word_width::{MathValue, WordKind},
};
use rable_logic::VerifiedProgram;
use rable_mir::{BinOp, Expr, ExprKind, Function, Place, Statement, Terminator, Ty};
use rable_semantics::{
    CopyMachineBlock, CopyMachineEvent, CopyMachineFill, CopyMachineFillKind,
    CopyMachineObservation, CopyMachinePlan, CopyMachineStage, CopyMachineTail, CopySourceEvent,
    CopySourceSite, CopySumGuard, Outcome, Value, WidthGuardPlan, compare_model_return, execute,
    execute_closed_o0_copy, model_closed_o0_sum_copy_elf,
};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

const FUEL: u64 = 100_000;
const LIMIT: usize = 256;
fn err(s: &str) -> String {
    format!("private fixed sum O0: {s}")
}
fn ae(e: super::asm::AsmError) -> String {
    err(&e.to_string())
}
fn word(t: &Ty) -> Result<WordKind, String> {
    WordKind::from_ty(t).map_err(|why| err(&format!("{why:?}")))
}

/// Exact original nominal all-unit declaration. Tags are canonical indices,
/// not language integers; no cast, ordering or arithmetic is admitted.
pub(super) fn enum_variants(ty: &Ty) -> Result<&[String], String> {
    let Ty::Enum { name, variants } = ty else {
        return Err(err("nominal unit enum expected"));
    };
    let identifier = |name: &str| {
        let mut bytes = name.bytes();
        bytes
            .next()
            .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
            && bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
    };
    let mut seen = BTreeSet::new();
    if !identifier(name)
        || variants.is_empty()
        || variants.len() > 16
        || variants
            .iter()
            .any(|name| !identifier(name) || !seen.insert(name))
    {
        return Err(err("invalid original nominal unit enum declaration"));
    }
    Ok(variants)
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum LocalMode {
    Nominal,
    #[cfg(any(
        all(test, feature = "own-o0-nominal-copy-locals-private"),
        feature = "own-o0-nominal-copy-locals-model"
    ))]
    CopyLocals,
}

impl LocalMode {
    fn shape(self, ty: &Ty) -> Result<Shape<'_>, String> {
        match self {
            Self::Nominal => Shape::new(ty),
            #[cfg(any(
                all(test, feature = "own-o0-nominal-copy-locals-private"),
                feature = "own-o0-nominal-copy-locals-model"
            ))]
            Self::CopyLocals if is_copy_aggregate(ty) => {
                let shape = copy_local_shape(ty)?;
                Ok(Shape {
                    ty,
                    words: shape.word_count(),
                    variants: vec![],
                })
            }
            #[cfg(any(
                all(test, feature = "own-o0-nominal-copy-locals-private"),
                feature = "own-o0-nominal-copy-locals-model"
            ))]
            Self::CopyLocals => Shape::new(ty),
        }
    }
}

#[cfg(any(
    all(test, feature = "own-o0-nominal-copy-locals-private"),
    feature = "own-o0-nominal-copy-locals-model"
))]
fn is_copy_aggregate(ty: &Ty) -> bool {
    matches!(ty, Ty::Record { .. } | Ty::Array(..))
}

#[cfg(any(
    all(test, feature = "own-o0-nominal-copy-locals-private"),
    feature = "own-o0-nominal-copy-locals-model"
))]
fn copy_local_shape(ty: &Ty) -> Result<crate::o0::copy_abi::CopyShape<'_>, String> {
    // Reuse existing ordinary Copy layout and its independent original
    // scalar-leaf width, with a nonempty local-only envelope. No nominal
    // payload nested in records/arrays or borrowed/owned runtime data.
    fn nonempty(t: &Ty, depth: usize) -> Result<(), String> {
        if depth > 64 {
            return Err(err("nominal local Copy shape depth"));
        }
        match t {
            Ty::Record { fields, .. } if !fields.is_empty() => {
                for (_, field) in fields {
                    nonempty(field, depth + 1)?;
                }
            }
            Ty::Array(elem, n) if *n > 0 => nonempty(elem, depth + 1)?,
            _ => {
                word(t)?;
            }
        }
        Ok(())
    }
    nonempty(ty, 0)?;
    let shape = crate::o0::copy_abi::CopyShape::new(ty)?;
    if shape.word_count() == 0
        || shape.word_count() > 32
        || shape.word_count() != crate::o0::copy_source_facts::words(ty)?
    {
        return Err(err("nominal local Copy exact original source shape"));
    }
    Ok(shape)
}

#[derive(Clone, Debug)]
struct Shape<'p> {
    ty: &'p Ty,
    words: usize,
    // Every declared variant has its own disjoint field range, including
    // inactive variant slots, never an overlapping tagged union.
    variants: Vec<Vec<(usize, WordKind)>>,
}
impl<'p> Shape<'p> {
    fn new(ty: &'p Ty) -> Result<Self, String> {
        let Ty::Sum { variants, .. } = ty else {
            if matches!(ty, Ty::Enum { .. }) {
                enum_variants(ty)?;
            } else {
                word(ty)?;
            }
            return Ok(Self {
                ty,
                words: 1,
                variants: vec![],
            });
        };
        let layout = ty
            .sum_layout()
            .ok_or_else(|| err("original nominal sum layout"))?;
        if !layout.scalar_only || layout.variants.len() != variants.len() {
            return Err(err("first sum route only scalar payloads"));
        }
        let mut at = 1;
        let mut regions = vec![];
        for ((_, fields), v) in variants.iter().zip(&layout.variants) {
            if fields.len() != v.fields.len() {
                return Err(err("original variant extent"));
            }
            let mut cells = vec![];
            for (field, stored) in fields.iter().zip(&v.fields) {
                if stored.offset != at || stored.words != 1 {
                    return Err(err("original sum lane offset"));
                }
                cells.push((at, word(field)?));
                at += 1;
            }
            regions.push(cells);
        }
        if at != layout.words || at > 32 {
            return Err(err("original sum total extent"));
        }
        Ok(Self {
            ty,
            words: at,
            variants: regions,
        })
    }
    fn is_sum(&self) -> bool {
        !self.variants.is_empty()
    }
}
#[derive(Clone, Debug)]
struct Local<'p> {
    first: usize,
    shape: Shape<'p>,
}
#[derive(Debug)]
enum Scalar {
    Imm(u64),
    Load {
        root: usize,
        slot: usize,
    },
    Field {
        root: usize,
        tag: usize,
        variant: usize,
        payload: usize,
    },
    Equal {
        equal: bool,
        left: Box<Scalar>,
        right: Box<Scalar>,
    },
}
impl Scalar {
    fn roots(&self, out: &mut BTreeSet<usize>) {
        match self {
            Self::Imm(_) => {}
            Self::Load { root, .. } | Self::Field { root, .. } => {
                out.insert(*root);
            }
            Self::Equal { left, right, .. } => {
                left.roots(out);
                right.roots(out);
            }
        }
    }
    fn scratch(&self) -> usize {
        match self {
            Self::Equal { left, right, .. } => left.scratch().max(1 + right.scratch()),
            _ => 0,
        }
    }
}
#[derive(Debug)]
enum Fill {
    Word(Scalar),
    Whole {
        root: usize,
        from: usize,
        words: usize,
    },
}
fn fill_words(fills: &[Fill]) -> usize {
    fills
        .iter()
        .map(|f| match f {
            Fill::Word(_) => 1,
            Fill::Whole { words, .. } => *words,
        })
        .sum()
}
#[derive(Debug)]
struct Stage<'p> {
    site: CopySourceSite,
    ty: &'p Ty,
    dest: Option<usize>,
    fills: Vec<Fill>,
    words: usize,
}
impl Stage<'_> {
    fn roots(&self) -> BTreeSet<usize> {
        let mut out = BTreeSet::new();
        for f in &self.fills {
            match f {
                Fill::Word(s) => s.roots(&mut out),
                Fill::Whole { root, .. } => {
                    out.insert(*root);
                }
            }
        }
        out
    }
}
#[derive(Debug)]
struct Block<'p> {
    stages: Vec<Stage<'p>>,
    tail: CopyMachineTail,
}
#[derive(Debug)]
struct Plan<'p> {
    f: &'p Function,
    locals: Vec<Local<'p>>,
    blocks: Vec<Block<'p>>,
    local_words: usize,
    stage_words: usize,
    scratch_words: usize,
    frame: FrameLayout,
}

struct Planner<'p> {
    locals: Vec<Local<'p>>,
    nodes: usize,
    saw_enum: bool,
    mode: LocalMode,
    #[cfg(any(
        all(test, feature = "own-o0-nominal-copy-locals-private"),
        feature = "own-o0-nominal-copy-locals-model"
    ))]
    adjacent: Option<crate::o0::copy_lower::Adjacent<'p>>,
}
impl<'p> Planner<'p> {
    fn budget(&mut self, depth: usize) -> Result<(), String> {
        self.nodes = self
            .nodes
            .checked_add(1)
            .ok_or_else(|| err("node overflow"))?;
        if self.nodes > 16384 || depth > 64 {
            return Err(err("node/depth budget"));
        }
        Ok(())
    }
    fn local(&self, id: usize, ty: &Ty) -> Result<&Local<'p>, String> {
        let l = self
            .locals
            .get(id)
            .ok_or_else(|| err("source local absent"))?;
        if l.shape.ty != ty {
            return Err(err("exact original local type differs"));
        }
        Ok(l)
    }
    #[cfg(any(
        all(test, feature = "own-o0-nominal-copy-locals-private"),
        feature = "own-o0-nominal-copy-locals-model"
    ))]
    fn copy_projection(&mut self, e: &Expr, depth: usize) -> Result<(usize, usize), String> {
        self.budget(depth)?;
        let shape = copy_local_shape(&e.ty)?;
        match &e.kind {
            ExprKind::Local(id) => {
                let local = self.local(*id, &e.ty)?;
                if local.shape.words != shape.word_count() {
                    return Err(err("nominal local Copy root extent"));
                }
                Ok((*id, local.first))
            }
            ExprKind::Field(base, _) | ExprKind::Index(base, _) if is_copy_aggregate(&base.ty) => {
                let (root, first) = self.copy_projection(base, depth + 1)?;
                let parent = copy_local_shape(&base.ty)?;
                let projection = match &e.kind {
                    ExprKind::Field(_, i) => parent.field(*i)?,
                    ExprKind::Index(_, index) => {
                        let (i, _) =
                            crate::o0::copy_lower::fixed_index(index, &parent, &mut self.adjacent)?;
                        parent.element(i)?
                    }
                    _ => unreachable!(),
                };
                if projection.shape.ty() != &e.ty
                    || projection.shape.word_count() != shape.word_count()
                    || projection
                        .offset
                        .checked_add(shape.word_count())
                        .is_none_or(|end| end > parent.word_count())
                {
                    return Err(err(
                        "nominal local Copy exact projection source type/extent",
                    ));
                }
                Ok((root, first + projection.offset))
            }
            _ => Err(err(
                "nominal local Copy requires materialized original local projection",
            )),
        }
    }

    #[cfg(any(
        all(test, feature = "own-o0-nominal-copy-locals-private"),
        feature = "own-o0-nominal-copy-locals-model"
    ))]
    fn copy_fills(&mut self, e: &Expr, depth: usize) -> Result<Vec<Fill>, String> {
        self.budget(depth)?;
        if !is_copy_aggregate(&e.ty) {
            return Ok(vec![Fill::Word(self.scalar(e, depth + 1)?)]);
        }
        let shape = copy_local_shape(&e.ty)?;
        let fills = match &e.kind {
            ExprKind::Local(_) | ExprKind::Field(..) | ExprKind::Index(..) => {
                let (root, from) = self.copy_projection(e, depth + 1)?;
                vec![Fill::Whole {
                    root,
                    from,
                    words: shape.word_count(),
                }]
            }
            ExprKind::Record(values) | ExprKind::Array(values) => {
                let count = match &e.ty {
                    Ty::Record { fields, .. } if matches!(e.kind, ExprKind::Record(..)) => {
                        fields.len()
                    }
                    Ty::Array(_, n) if matches!(e.kind, ExprKind::Array(..)) => *n,
                    _ => return Err(err("nominal local Copy constructor kind")),
                };
                if count != values.len() {
                    return Err(err("nominal local Copy constructor extent"));
                }
                let mut out = vec![];
                let mut cursor = 0;
                for (i, v) in values.iter().enumerate() {
                    let projection = if matches!(e.kind, ExprKind::Record(..)) {
                        shape.field(i)?
                    } else {
                        shape.element(i)?
                    };
                    if projection.offset != cursor || projection.shape.ty() != &v.ty {
                        return Err(err("nominal local Copy constructor field identity/order"));
                    }
                    // Ordinary fixed Copy does not allow an unconsumed
                    // adjacent guard to be lent to nested constructor values;
                    // MIR must materialize indexed scalar inputs first.
                    self.adjacent = None;
                    let field = self.copy_fills(v, depth + 1)?;
                    let width = fill_words(&field);
                    if width != projection.shape.word_count() {
                        return Err(err("nominal local Copy constructor projected extent"));
                    }
                    cursor += width;
                    out.extend(field);
                }
                if cursor != shape.word_count() {
                    return Err(err("nominal local Copy constructor complete extent"));
                }
                out
            }
            _ => return Err(err("nominal local Copy unsupported aggregate expression")),
        };
        if fill_words(&fills) != shape.word_count() {
            return Err(err("nominal local Copy full stage extent"));
        }
        Ok(fills)
    }

    fn enum_operand(&mut self, e: &Expr, depth: usize) -> Result<Scalar, String> {
        self.budget(depth)?;
        let variants = enum_variants(&e.ty)?;
        self.saw_enum = true;
        match &e.kind {
            ExprKind::EnumVariant(tag) if *tag < variants.len() => Ok(Scalar::Imm(*tag as u64)),
            ExprKind::Local(id) => {
                let l = self.local(*id, &e.ty)?;
                Ok(Scalar::Load {
                    root: *id,
                    slot: l.first,
                })
            }
            _ => Err(err("unsupported original unit enum operand or tag")),
        }
    }
    fn scalar(&mut self, e: &Expr, depth: usize) -> Result<Scalar, String> {
        self.budget(depth)?;
        let kind = word(&e.ty)?;
        match &e.kind {
            ExprKind::Int(n) => Ok(Scalar::Imm(
                kind.encode(MathValue::Integer(*n))
                    .map_err(|why| err(&format!("literal {why:?}")))?,
            )),
            ExprKind::Bool(b) => Ok(Scalar::Imm(
                kind.encode(MathValue::Bool(*b))
                    .map_err(|why| err(&format!("bool {why:?}")))?,
            )),
            ExprKind::Local(id) => {
                let l = self.local(*id, &e.ty)?;
                Ok(Scalar::Load {
                    root: *id,
                    slot: l.first,
                })
            }
            ExprKind::SumTag(base) if e.ty == Ty::U64 => {
                let ExprKind::Local(id) = base.kind else {
                    return Err(err("tag requires original local"));
                };
                let l = self.local(id, &base.ty)?;
                if !l.shape.is_sum() {
                    return Err(err("tag of non-sum"));
                }
                Ok(Scalar::Load {
                    root: id,
                    slot: l.first,
                })
            }
            ExprKind::SumField {
                base,
                variant,
                field,
            } => {
                let ExprKind::Local(id) = base.kind else {
                    return Err(err("payload requires original local"));
                };
                let l = self.local(id, &base.ty)?;
                let Ty::Sum { variants, .. } = l.shape.ty else {
                    return Err(err("payload of non-sum"));
                };
                let original = variants
                    .get(*variant)
                    .and_then(|v| v.1.get(*field))
                    .ok_or_else(|| err("original payload absent"))?;
                let (offset, lane) = *l
                    .shape
                    .variants
                    .get(*variant)
                    .and_then(|v| v.get(*field))
                    .ok_or_else(|| err("payload lane absent"))?;
                if original != &e.ty || lane != kind {
                    return Err(err("exact payload type differs"));
                }
                Ok(Scalar::Field {
                    root: id,
                    tag: l.first,
                    variant: *variant,
                    payload: l.first + offset,
                })
            }
            ExprKind::Binary(op, a, b)
                if matches!(op, BinOp::Eq | BinOp::Ne) && e.ty == Ty::Bool && a.ty == b.ty =>
            {
                let (left, right) = if matches!(a.ty, Ty::Enum { .. }) {
                    (
                        self.enum_operand(a, depth + 1)?,
                        self.enum_operand(b, depth + 1)?,
                    )
                } else {
                    word(&a.ty)?;
                    (self.scalar(a, depth + 1)?, self.scalar(b, depth + 1)?)
                };
                Ok(Scalar::Equal {
                    equal: *op == BinOp::Eq,
                    left: Box::new(left),
                    right: Box::new(right),
                })
            }
            #[cfg(any(
                all(test, feature = "own-o0-nominal-copy-locals-private"),
                feature = "own-o0-nominal-copy-locals-model"
            ))]
            ExprKind::Field(..) | ExprKind::Index(..) if self.mode == LocalMode::CopyLocals => {
                let (root, slot) = self.copy_projection(e, depth + 1)?;
                Ok(Scalar::Load { root, slot })
            }
            _ => Err(err("unsupported stored scalar operation")),
        }
    }
    fn value_fills(&mut self, e: &'p Expr) -> Result<(Vec<Fill>, usize), String> {
        self.budget(0)?;
        let shape = self.mode.shape(&e.ty)?;
        #[cfg(any(
            all(test, feature = "own-o0-nominal-copy-locals-private"),
            feature = "own-o0-nominal-copy-locals-model"
        ))]
        if self.mode == LocalMode::CopyLocals && is_copy_aggregate(&e.ty) {
            return Ok((self.copy_fills(e, 0)?, shape.words));
        }
        let fills = if shape.is_sum() {
            match &e.kind {
                ExprKind::Local(id) => {
                    let l = self.local(*id, &e.ty)?;
                    vec![Fill::Whole {
                        root: *id,
                        from: l.first,
                        words: shape.words,
                    }]
                }
                ExprKind::SumVariant { variant, fields } => {
                    let Ty::Sum { variants, .. } = shape.ty else {
                        unreachable!()
                    };
                    let active = &variants
                        .get(*variant)
                        .ok_or_else(|| err("constructor tag outside declaration"))?
                        .1;
                    if active.len() != fields.len()
                        || active.iter().zip(fields).any(|(t, e)| t != &e.ty)
                    {
                        return Err(err("constructor payload source type differs"));
                    }
                    let mut fills = vec![Fill::Word(Scalar::Imm(*variant as u64))];
                    for (i, cells) in shape.variants.iter().enumerate() {
                        for (j, &(offset, _)) in cells.iter().enumerate() {
                            if offset != fills.len() {
                                return Err(err("constructor disjoint lane order"));
                            }
                            let x = if i == *variant {
                                self.scalar(&fields[j], 1)?
                            } else {
                                Scalar::Imm(0)
                            };
                            fills.push(Fill::Word(x));
                        }
                    }
                    fills
                }
                _ => return Err(err("unsupported sum value")),
            }
        } else if matches!(shape.ty, Ty::Enum { .. }) {
            vec![Fill::Word(self.enum_operand(e, 0)?)]
        } else {
            vec![Fill::Word(self.scalar(e, 0)?)]
        };
        let count = fill_words(&fills);
        if count != shape.words {
            return Err(err("incomplete exact stage"));
        }
        Ok((fills, shape.words))
    }
    fn stage(
        &mut self,
        e: &'p Expr,
        site: CopySourceSite,
        dest: Option<usize>,
    ) -> Result<Stage<'p>, String> {
        let (fills, words) = self.value_fills(e)?;
        Ok(Stage {
            site,
            ty: &e.ty,
            dest,
            fills,
            words,
        })
    }
}
fn edges(t: &CopyMachineTail) -> Vec<usize> {
    match *t {
        CopyMachineTail::Jump(to) => vec![to],
        CopyMachineTail::Branch(y, n) => vec![y, n],
        _ => vec![],
    }
}
fn plan(proof: &VerifiedProgram) -> Result<Plan<'_>, String> {
    let [f] = proof.program().functions.as_slice() else {
        return Err(err("one original main only"));
    };
    if f.name != "main"
        || !f.total
        || !f.verified
        || !f.params.is_empty()
        || f.blocks.is_empty()
        || f.blocks.len() > LIMIT
        || f.entry >= f.blocks.len()
        || f.locals.len() > LIMIT
        || f.requires
            .iter()
            .any(|e| e.ty != Ty::Bool || e.kind != ExprKind::Bool(true))
    {
        return Err(err("original closed source shape"));
    }
    word(&f.ret)?;
    let mut locals = vec![];
    let mut names = BTreeMap::new();
    let mut local_words = 0usize;
    for l in &f.locals {
        let shape = Shape::new(&l.ty)?;
        if let Ty::Sum { name, .. } | Ty::Enum { name, .. } = shape.ty
            && names
                .insert(name, shape.ty)
                .is_some_and(|old| old != shape.ty)
        {
            return Err(err("conflicting nominal source declaration"));
        }
        locals.push(Local {
            first: local_words,
            shape,
        });
        local_words = local_words
            .checked_add(locals.last().unwrap().shape.words)
            .filter(|&n| n <= LIMIT)
            .ok_or_else(|| err("local bank bound"))?;
    }
    // The original verifier scans nominal identity of ALL occurrences,
    // including constructor-only literals, contracts and dead blocks.
    let has_nominal_local = locals
        .iter()
        .any(|l| l.shape.is_sum() || matches!(l.shape.ty, Ty::Enum { .. }));
    let mut p = Planner {
        locals,
        nodes: 0,
        saw_enum: false,
        mode: LocalMode::Nominal,
        #[cfg(any(
            all(test, feature = "own-o0-nominal-copy-locals-private"),
            feature = "own-o0-nominal-copy-locals-model"
        ))]
        adjacent: None,
    };
    let mut blocks = vec![];
    let mut ids = BTreeSet::new();
    let mut statement_count = 0usize;
    for (block, b) in f.blocks.iter().enumerate() {
        statement_count = statement_count
            .checked_add(b.statements.len())
            .filter(|&n| n <= 4096)
            .ok_or_else(|| err("stored statement budget"))?;
        let dead = proof.block_unreachable(&f.name, block);
        let mut stages = vec![];
        for (statement, s) in b.statements.iter().enumerate() {
            match s {
                Statement::Check { id, .. }
                    if ids.insert(*id) && (dead || proof.check_proved(&f.name, *id)) => {}
                Statement::Assign {
                    place: Place::Local(id),
                    value,
                } => {
                    p.local(*id, &value.ty)?;
                    stages.push(p.stage(
                        value,
                        CopySourceSite::Assign { block, statement },
                        Some(*id),
                    )?);
                }
                _ => return Err(err("unsupported original stored check/place/call")),
            }
        }
        let tail = match &b.terminator {
            Terminator::Goto(to) if *to < f.blocks.len() => CopyMachineTail::Jump(*to),
            Terminator::Branch {
                condition,
                then_block,
                else_block,
            } if condition.ty == Ty::Bool
                && *then_block < f.blocks.len()
                && *else_block < f.blocks.len() =>
            {
                stages.push(p.stage(condition, CopySourceSite::Branch { block }, None)?);
                CopyMachineTail::Branch(*then_block, *else_block)
            }
            Terminator::Return(e) if e.ty == f.ret => {
                stages.push(p.stage(e, CopySourceSite::Return { block }, None)?);
                CopyMachineTail::Return
            }
            Terminator::Unreachable if dead => CopyMachineTail::Dead,
            _ => return Err(err("unsupported original terminator")),
        };
        blocks.push(if dead {
            Block {
                stages: vec![],
                tail: CopyMachineTail::Dead,
            }
        } else {
            Block { stages, tail }
        });
    }
    if !has_nominal_local && !p.saw_enum {
        return Err(err("no nominal sum or unit enum source"));
    }
    if matches!(blocks[f.entry].tail, CopyMachineTail::Dead) {
        return Err(err("dead root"));
    }
    let mut indegree = vec![0usize; blocks.len()];
    for b in &blocks {
        for to in edges(&b.tail) {
            if !matches!(blocks[to].tail, CopyMachineTail::Dead) {
                indegree[to] += 1;
            }
        }
    }
    if indegree[f.entry] != 0 {
        return Err(err("cyclic entry"));
    }
    let mut queue = VecDeque::from([f.entry]);
    let mut state = vec![None; blocks.len()];
    state[f.entry] = Some(BTreeSet::new());
    let mut visited = 0;
    while let Some(i) = queue.pop_front() {
        let mut init = state[i]
            .take()
            .ok_or_else(|| err("original incoming root state absent"))?;
        visited += 1;
        for st in &blocks[i].stages {
            if !st.roots().is_subset(&init) {
                return Err(err("uninitialized source root"));
            }
            if let Some(id) = st.dest {
                init.insert(id);
            }
        }
        for to in edges(&blocks[i].tail) {
            if matches!(blocks[to].tail, CopyMachineTail::Dead) {
                continue;
            }
            if let Some(incoming) = state[to].as_mut() {
                incoming.retain(|v| init.contains(v));
            } else {
                state[to] = Some(init.clone());
            }
            indegree[to] -= 1;
            if indegree[to] == 0 {
                queue.push_back(to);
            }
        }
    }
    if visited
        != blocks
            .iter()
            .filter(|b| !matches!(b.tail, CopyMachineTail::Dead))
            .count()
    {
        return Err(err("cyclic or disconnected live blocks"));
    }
    let stage_words = blocks
        .iter()
        .flat_map(|b| &b.stages)
        .map(|s| s.words)
        .max()
        .unwrap_or(0);
    let scratch_words = blocks
        .iter()
        .flat_map(|b| &b.stages)
        .flat_map(|s| &s.fills)
        .filter_map(|f| match f {
            Fill::Word(s) => Some(s.scratch()),
            _ => None,
        })
        .max()
        .unwrap_or(0);
    let total = local_words
        .checked_add(stage_words)
        .and_then(|n| n.checked_add(scratch_words))
        .filter(|&n| n <= LIMIT)
        .ok_or_else(|| err("frame bank bound"))?;
    let frame = FrameLayout::new(total).map_err(ae)?;
    Ok(Plan {
        f,
        locals: p.locals,
        blocks,
        local_words,
        stage_words,
        scratch_words,
        frame,
    })
}

#[derive(Debug, Eq, PartialEq)]
struct Emission {
    original: Function,
    text: Vec<u8>,
    machine: CopyMachinePlan,
    guards: Vec<CopySumGuard>,
    sites: Vec<(CopySourceSite, Ty)>,
}
struct Emit<'p> {
    a: Assembler,
    p: &'p Plan<'p>,
    trap: Option<Label>,
    guards: Vec<CopySumGuard>,
}
impl Emit<'_> {
    fn load(&mut self, r: Register, slot: usize) -> Result<(), String> {
        self.a
            .load(r, self.p.frame.slot(slot).map_err(ae)?)
            .map_err(ae)
    }
    fn store(&mut self, slot: usize, r: Register) -> Result<(), String> {
        self.a
            .store(self.p.frame.slot(slot).map_err(ae)?, r)
            .map_err(ae)
    }
    fn scalar(
        &mut self,
        s: &Scalar,
        stage: usize,
        depth: usize,
        reads: &mut Vec<usize>,
    ) -> Result<(), String> {
        use Register::{Rax, Rcx};
        match s {
            Scalar::Imm(v) => self.a.mov_imm(Rax, *v).map_err(ae),
            Scalar::Load { slot, .. } => {
                reads.push(*slot);
                self.load(Rax, *slot)
            }
            Scalar::Field {
                tag,
                variant,
                payload,
                ..
            } => {
                let start = self.a.position();
                self.load(Rax, *tag)?;
                self.a.mov_imm(Rcx, *variant as u64).map_err(ae)?;
                self.a.cmp(Rax, Rcx).map_err(ae)?;
                let trap = if let Some(label) = self.trap {
                    label
                } else {
                    let label = self.a.new_label().map_err(ae)?;
                    self.trap = Some(label);
                    label
                };
                self.a.jcc(Condition::Ne, trap).map_err(ae)?;
                self.load(Rax, *payload)?;
                reads.extend([*tag, *payload]);
                self.guards.push(CopySumGuard {
                    stage,
                    start,
                    tag_slot: *tag,
                    variant: *variant as u64,
                    payload_slot: *payload,
                });
                Ok(())
            }
            Scalar::Equal { equal, left, right } => {
                if depth >= self.p.scratch_words {
                    return Err(err("scalar scratch outside bank"));
                }
                let at = self.p.local_words + self.p.stage_words + depth;
                self.scalar(left, stage, depth, reads)?;
                self.store(at, Rax)?;
                self.scalar(right, stage, depth + 1, reads)?;
                self.load(Rcx, at)?;
                self.a.cmp(Rcx, Rax).map_err(ae)?;
                self.a
                    .setcc(Rax, if *equal { Condition::Eq } else { Condition::Ne })
                    .map_err(ae)
            }
        }
    }
    fn stage(&mut self, s: &Stage<'_>, id: usize) -> Result<CopyMachineStage, String> {
        use Register::Rax;
        let start = self.a.position();
        let base = self.p.local_words;
        let mut fills = vec![];
        let mut to = 0;
        for fill in &s.fills {
            let lo = self.a.position();
            let (words, kind) = match fill {
                Fill::Whole { from, words, .. } => {
                    for i in 0..*words {
                        self.load(Rax, from + i)?;
                        self.store(base + to + i, Rax)?;
                    }
                    (*words, CopyMachineFillKind::Copy { from: *from })
                }
                Fill::Word(Scalar::Imm(v)) => {
                    self.a.mov_imm(Rax, *v).map_err(ae)?;
                    self.store(base + to, Rax)?;
                    (1, CopyMachineFillKind::Immediate(*v))
                }
                Fill::Word(Scalar::Load { slot, .. }) => {
                    self.load(Rax, *slot)?;
                    self.store(base + to, Rax)?;
                    (1, CopyMachineFillKind::Copy { from: *slot })
                }
                Fill::Word(s) => {
                    let mut reads = vec![];
                    self.scalar(s, id, 0, &mut reads)?;
                    self.store(base + to, Rax)?;
                    (1, CopyMachineFillKind::Scalar { reads })
                }
            };
            fills.push(CopyMachineFill {
                to,
                words,
                start: lo,
                end: self.a.position(),
                kind,
            });
            to += words;
        }
        if to != s.words {
            return Err(err("stage extent differs"));
        }
        let end = self.a.position();
        let dest = s.dest.map(|i| self.p.locals[i].first);
        if let Some(at) = dest {
            for i in 0..s.words {
                self.load(Rax, base + i)?;
                self.store(at + i, Rax)?;
            }
        } else {
            if s.words != 1 {
                return Err(err("non-scalar root tail"));
            }
            self.load(Rax, base)?;
        }
        Ok(CopyMachineStage {
            id,
            start,
            end,
            commit_end: self.a.position(),
            words: s.words,
            dest,
            fills,
        })
    }
}
fn emit(p: &Plan<'_>) -> Result<Emission, String> {
    let mut a = Assembler::new();
    let labels = (0..p.blocks.len())
        .map(|_| a.new_label().map_err(ae))
        .collect::<Result<Vec<_>, _>>()?;
    a.prologue(p.frame).map_err(ae)?;
    a.jmp(labels[p.f.entry]).map_err(ae)?;
    let mut e = Emit {
        a,
        p,
        trap: None,
        guards: vec![],
    };
    let mut offsets = vec![];
    let mut sites = vec![];
    let mut blocks = vec![];
    for (i, b) in p.blocks.iter().enumerate() {
        e.a.bind(labels[i]).map_err(ae)?;
        offsets.push(e.a.position());
        let mut stages = vec![];
        for st in &b.stages {
            let id = sites.len();
            sites.push((st.site, st.ty.clone()));
            stages.push(e.stage(st, id)?);
        }
        match b.tail {
            CopyMachineTail::Jump(to) => e.a.jmp(labels[to]).map_err(ae)?,
            CopyMachineTail::Branch(y, n) => {
                e.a.test(Register::Rax, Register::Rax).map_err(ae)?;
                e.a.jcc(Condition::Ne, labels[y]).map_err(ae)?;
                e.a.jmp(labels[n]).map_err(ae)?;
            }
            CopyMachineTail::Return => e.a.epilogue().map_err(ae)?,
            CopyMachineTail::Dead => e.a.trap().map_err(ae)?,
        }
        blocks.push(CopyMachineBlock {
            stages,
            tail: b.tail.clone(),
        });
    }
    let trap_offset = if let Some(trap) = e.trap {
        let at = e.a.position();
        e.a.bind(trap).map_err(ae)?;
        e.a.trap().map_err(ae)?;
        Some(at)
    } else {
        None
    };
    Ok(Emission {
        original: p.f.clone(),
        text: e.a.finish().map_err(ae)?,
        machine: CopyMachinePlan {
            width: WidthGuardPlan {
                frame_bytes: p.frame.frame_bytes() as usize,
                block_offsets: offsets,
                trap_offset,
                guards: vec![],
            },
            entry: p.f.entry,
            local_words: p.local_words,
            stage_words: p.stage_words,
            scalar_words: p.scratch_words,
            blocks,
        },
        guards: e.guards,
        sites,
    })
}

// Independent source Value -> observed lane encoding. Does not use Shape,
// stage fills, emitter, or physical-offset metadata.
pub(super) fn flatten(v: &Value, t: &Ty) -> Result<Vec<u64>, String> {
    let bits = match (v, t) {
        (
            Value::Sum {
                name,
                variant,
                fields,
            },
            Ty::Sum { name: n, variants },
        ) if name == n => {
            let active = variants
                .iter()
                .position(|(tag, _)| tag == variant)
                .ok_or_else(|| err("source active tag"))?;
            let ty = &variants[active].1;
            if fields.len() != ty.len() {
                return Err(err("source payload extent"));
            }
            let mut out = vec![active as u64];
            for (i, (_, fs)) in variants.iter().enumerate() {
                for (j, t) in fs.iter().enumerate() {
                    if i == active {
                        out.extend(flatten(&fields[j], t)?);
                    } else {
                        word(t)?;
                        out.push(0);
                    }
                }
            }
            if t.sum_layout()
                .is_none_or(|x| x.words != out.len() || !x.scalar_only)
            {
                return Err(err("source original sum wire extent"));
            }
            return Ok(out);
        }
        (Value::Enum { name, variant }, Ty::Enum { name: original, .. }) if name == original => {
            enum_variants(t)?
                .iter()
                .position(|v| v == variant)
                .ok_or_else(|| err("independent original unit enum variant absent"))?
                as u64
        }
        (Value::I8(v), Ty::I8) => *v as u64,
        (Value::I16(v), Ty::I16) => *v as u64,
        (Value::I32(v), Ty::I32) => *v as u64,
        (Value::I64(v), Ty::I64) => *v as u64,
        (Value::U8(v), Ty::U8) => u64::from(*v),
        (Value::U16(v), Ty::U16) => u64::from(*v),
        (Value::U32(v), Ty::U32) => u64::from(*v),
        (Value::U64(v), Ty::U64) => *v,
        (Value::Bool(v), Ty::Bool) => u64::from(*v),
        _ => return Err(err("independent source value type differs")),
    };
    Ok(vec![bits])
}
fn frame(f: &Function, values: &[Option<Value>]) -> Result<Vec<Option<u64>>, String> {
    if f.locals.len() != values.len() {
        return Err(err("source frame extent"));
    }
    let mut out = vec![];
    for (l, v) in f.locals.iter().zip(values) {
        if let Some(v) = v {
            out.extend(flatten(v, &l.ty)?.into_iter().map(Some));
        } else {
            let count = if let Ty::Sum { variants, .. } = &l.ty {
                1 + variants.iter().map(|(_, f)| f.len()).sum::<usize>()
            } else {
                if matches!(l.ty, Ty::Enum { .. }) {
                    enum_variants(&l.ty)?;
                } else {
                    word(&l.ty)?;
                }
                1
            };
            out.extend(std::iter::repeat_n(None, count));
        }
    }
    Ok(out)
}
fn observe(
    proof: &VerifiedProgram,
    e: &Emission,
    image: &[u8],
) -> Result<CopyMachineObservation, String> {
    let p = plan(proof)?;
    if emit(&p)? != *e || image.get(193..) != Some(e.text.as_slice()) {
        return Err(err("original emission binding differs"));
    }
    let actual = model_closed_o0_sum_copy_elf(image, FUEL, &e.machine, &e.guards)?;
    compare_source(proof, &e.sites, &actual)?;
    Ok(actual)
}
fn compare_source(
    proof: &VerifiedProgram,
    sites: &[(CopySourceSite, Ty)],
    actual: &CopyMachineObservation,
) -> Result<(), String> {
    let [f] = proof.program().functions.as_slice() else {
        return Err(err("independent original source closure differs"));
    };
    let (result, source) = execute_closed_o0_copy(proof.program(), FUEL)?;
    let independent = execute(proof.program(), "main", &[], FUEL);
    if independent != Outcome::Returned(result) || source.len() != actual.events.len() {
        return Err(err("independent source outcome/trace extent"));
    }
    for (s, a) in source.into_iter().zip(&actual.events) {
        match (s, a) {
            (CopySourceEvent::Enter(s), CopyMachineEvent::Enter(a)) if s == *a => {}
            (
                CopySourceEvent::Stage {
                    site,
                    before,
                    rhs,
                    after,
                },
                CopyMachineEvent::Stage {
                    id,
                    before: pre,
                    rhs: words,
                    after: post,
                },
            ) => {
                let (want, ty) = sites.get(*id).ok_or_else(|| err("actual unknown stage"))?;
                if &site != want
                    || frame(f, &before)? != *pre
                    || flatten(&rhs, ty)? != *words
                    || frame(f, &after)? != *post
                {
                    return Err(err(
                        "independent source complete stage/commit lane trace differs",
                    ));
                }
            }
            _ => return Err(err("source stage chronology differs")),
        }
    }
    compare_model_return(&independent, &actual.elf)
}
fn candidate(proof: &VerifiedProgram) -> Result<(Emission, Vec<u8>), String> {
    let e = emit(&plan(proof)?)?;
    let image = super::image(&super::Text::new(e.text.clone(), 0)?)?;
    Ok((e, image))
}

/// The normal experimental feature retains the same immutable own emission
/// and independently observed original proof shape as the private gate.
/// No caller-provided metadata or artifact bytes can select this route.
#[cfg(feature = "own-o0-experimental")]
#[derive(Debug)]
pub(super) struct Candidate {
    emission: Emission,
    bytes: Vec<u8>,
}
#[cfg(feature = "own-o0-experimental")]
impl Candidate {
    pub(super) fn build(proof: &VerifiedProgram) -> Result<Self, String> {
        let (emission, bytes) = candidate(proof)?;
        Ok(Self { emission, bytes })
    }
    pub(super) fn bytes(&self) -> &[u8] {
        &self.bytes
    }
    pub(super) fn check_binding(&self, proof: &VerifiedProgram) -> Result<(), String> {
        let (emission, bytes) = candidate(proof)?;
        if emission != self.emission || bytes != self.bytes {
            return Err(err("exact original proof and retained whole image differ"));
        }
        Ok(())
    }
    pub(super) fn observe(
        &self,
        proof: &VerifiedProgram,
    ) -> Result<CopyMachineObservation, String> {
        observe(proof, &self.emission, &self.bytes)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn proof(src: &str) -> VerifiedProgram {
        let m = rable_mir::lower(&rable_syntax::parse(src).unwrap()).unwrap();
        let report = rable_logic::verify(&m);
        report
            .verified
            .unwrap_or_else(|| panic!("{:?}", report.findings))
    }
    #[test]
    fn exact_scalar_payload_sum_copy_retag_match_and_full_stage_model() {
        let p = proof(
            "enum Reply { Empty, Fail(u8), Ok(i16,bool) }
            #[verified] #[total] fn main()->i16 ensures{result==301}{
              let mut r:Reply=Reply::Ok(301,true);
              let b:Reply=r; r=Reply::Fail(7);
              match b { Reply::Empty => {return 0;}, Reply::Fail(code) => {return 1;},
                Reply::Ok(value,ready) => {if ready {return value;} return 2;} }
            }",
        );
        let (e, b) = candidate(&p).unwrap();
        assert_eq!(candidate(&p).unwrap().1, b);
        let actual = observe(&p, &e, &b).unwrap();
        assert_eq!(actual.elf.exit_arg, 301);
        assert!(
            actual
                .events
                .iter()
                .any(|x| matches!(x,CopyMachineEvent::Stage{rhs,..} if rhs==&[2,0,301,1]))
        );
        assert!(
            actual
                .events
                .iter()
                .any(|x| matches!(x,CopyMachineEvent::Stage{rhs,..} if rhs==&[1,7,0,0]))
        );
        assert!(!e.guards.is_empty());
        // Direct independent machine guard mutation: do not rely on emitter
        // equality to reject wrong active discrimination.
        let mut raw = b.clone();
        // Missing and duplicated guard witnesses are rejected directly by
        // the independent actual decoder, even with unchanged object bytes.
        assert!(model_closed_o0_sum_copy_elf(&raw, FUEL, &e.machine, &[]).is_err());
        let mut duplicate = e.guards.clone();
        duplicate.push(e.guards[0]);
        assert!(model_closed_o0_sum_copy_elf(&raw, FUEL, &e.machine, &duplicate).is_err());
        let mut wrong = e.guards.clone();
        wrong[0].variant ^= 1;
        assert!(model_closed_o0_sum_copy_elf(&raw, FUEL, &e.machine, &wrong).is_err());
        let at = 193 + e.guards[0].start + 7 + 2;
        raw[at] ^= 1;
        assert!(model_closed_o0_sum_copy_elf(&raw, FUEL, &e.machine, &e.guards).is_err());
        assert!(rable_semantics::model_closed_o0_copy_elf(&b, FUEL, &e.machine).is_err());
    }
    #[test]
    fn exact_all_inactive_lanes_and_distinct_equal_extent_nominals() {
        let p = proof(
            "enum M { Empty, Some(u64), Other(bool) }
          enum N { Empty, Some(u64), Other(bool) }
          #[verified] #[total] fn main()->u64 ensures{result==18446744073709551615}{
            let mut x:M=M::Some(18446744073709551615); let y:M=x; x=M::Empty;
            let n:N=N::Other(true);
            if is_variant(n,N::Other) { return payload(y,M::Some,0); } return 0;
          }",
        );
        let (e, b) = candidate(&p).unwrap();
        let actual = observe(&p, &e, &b).unwrap();
        assert_eq!(actual.elf.exit_arg, u64::MAX);
        assert!(
            actual
                .events
                .iter()
                .any(|x| matches!(x,CopyMachineEvent::Stage{rhs,..} if rhs==&[0,0,0]))
        );
        let other=proof("enum M { Empty, Some(u64), Other(bool) }
            #[verified] #[total] fn main()->u64 ensures{result==42}{let x:M=M::Some(42);return payload(x,M::Some,0);}");
        assert!(observe(&other, &e, &b).is_err());
    }
    #[test]
    fn exact_original_layout_distinct_variant_regions_and_unsupported_shapes() {
        let ty = Ty::Sum {
            name: "R".into(),
            variants: vec![
                ("A".into(), vec![Ty::U8]),
                ("B".into(), vec![Ty::I16, Ty::Bool]),
                ("C".into(), vec![]),
            ],
        };
        let shape = Shape::new(&ty).unwrap();
        assert_eq!(shape.words, 4);
        assert_eq!(
            shape
                .variants
                .iter()
                .map(|v| v.iter().map(|(i, _)| *i).collect::<Vec<_>>())
                .collect::<Vec<_>>(),
            [vec![1], vec![2, 3], vec![]]
        );
        let nested = Ty::Sum {
            name: "N".into(),
            variants: vec![("A".into(), vec![ty]), ("B".into(), vec![])],
        };
        assert!(nested.sum_layout().is_some());
        assert!(Shape::new(&nested).is_err());
        let tag = Ty::Enum {
            name: "E".into(),
            variants: vec!["A".into(), "B".into()],
        };
        assert_eq!(Shape::new(&tag).unwrap().words, 1);
        assert!(word(&tag).is_err());
        let p = proof(
            "enum M { Empty, Some(u64) } #[verified] #[total] fn main()->u64 ensures{result==42}{let x:M=M::Some(42);return payload(x,M::Some,0);}",
        );
        assert!(super::super::copy_lower::plan_copy(&p).is_err());
        let (e, b) = candidate(&p).unwrap();
        let same_result_different_contract = proof(
            "enum M { Empty, Some(u64) } #[verified] #[total] fn main()->u64 ensures{result<=42}{let x:M=M::Some(42);return payload(x,M::Some,0);}",
        );
        assert!(observe(&same_result_different_contract, &e, &b).is_err());
        let mut bad = b.clone();
        let init = e
            .machine
            .blocks
            .iter()
            .flat_map(|b| &b.stages)
            .flat_map(|s| &s.fills)
            .find(|f| matches!(f.kind, CopyMachineFillKind::Immediate(1)))
            .unwrap();
        bad[193 + init.start + 2] ^= 1;
        assert!(model_closed_o0_sum_copy_elf(&bad, FUEL, &e.machine, &e.guards).is_err());
    }
    #[test]
    fn exact_all_unit_enum_ordinal_equality_and_inequality_no_launch() {
        let names = (0..16)
            .map(|i| format!("V{i}"))
            .collect::<Vec<_>>()
            .join(",");
        for i in 0..16 {
            for (op, other, expected) in [
                ("==", i, true),
                ("!=", i, false),
                ("!=", (i + 1) % 16, true),
                ("==", (i + 1) % 16, false),
            ] {
                let p = proof(&format!(
                    "enum State{{{names}}} #[verified] #[total] fn main()->bool ensures{{result=={expected}}} {{return State::V{i} {op} State::V{other};}}"
                ));
                let (e, b) = candidate(&p).unwrap();
                let actual = observe(&p, &e, &b).unwrap();
                assert_eq!(actual.elf.exit_arg, u64::from(expected));
                assert!(e.guards.is_empty()); // no fabricated payload checks
            }
        }
        let p = proof(
            r#"
enum State{Idle,Ready,Done}
enum Other{Idle,Ready,Done}
#[verified] #[total] fn main()->i32 ensures{result==-301} {
 let mut a:State=State::Idle;
 let previous:State=a;
 a=State::Done;
 let separate:Other=Other::Ready;
 if previous!=State::Idle {return 1;}
 if separate!=Other::Ready {return 2;}
 match a {
 State::Idle=>{return 0;},
 State::Ready=>{return 3;},
 State::Done=>{return -301;},
 }
}
"#,
        );
        let (e, b) = candidate(&p).unwrap();
        let actual = observe(&p, &e, &b).unwrap();
        assert_eq!(actual.elf.exit_arg, (-301i64) as u64);
        assert!(
            actual
                .events
                .iter()
                .any(|a| matches!(a, CopyMachineEvent::Stage { rhs, .. } if rhs == &[2]))
        );
        assert!(e.guards.is_empty());
    }

    #[test]
    fn exact_unit_enum_nominal_malformed_and_paired_tag_mutation_no_launch() {
        let tag = Ty::Enum {
            name: "State".into(),
            variants: vec!["Idle".into(), "Ready".into(), "Done".into()],
        };
        let other = Ty::Enum {
            name: "Other".into(),
            variants: vec!["Idle".into(), "Ready".into(), "Done".into()],
        };
        for malformed in [
            Ty::Enum {
                name: "Empty".into(),
                variants: vec![],
            },
            Ty::Enum {
                name: "Dup".into(),
                variants: vec!["A".into(), "A".into()],
            },
            Ty::Enum {
                name: "Bad".into(),
                variants: vec!["bad-name".into()],
            },
            Ty::Enum {
                name: "Big".into(),
                variants: (0..17).map(|i| format!("V{i}")).collect(),
            },
        ] {
            assert!(Shape::new(&malformed).is_err());
        }
        let mut planner = Planner {
            locals: vec![],
            nodes: 0,
            saw_enum: false,
            mode: LocalMode::Nominal,
            #[cfg(any(
                all(test, feature = "own-o0-nominal-copy-locals-private"),
                feature = "own-o0-nominal-copy-locals-model"
            ))]
            adjacent: None,
        };
        let variant = |ty: &Ty, tag| Expr {
            ty: ty.clone(),
            kind: ExprKind::EnumVariant(tag),
        };
        let binary = |op, left, right, ty| Expr {
            ty,
            kind: ExprKind::Binary(op, Box::new(left), Box::new(right)),
        };
        assert!(planner.enum_operand(&variant(&tag, 3), 0).is_err());
        assert!(
            planner
                .enum_operand(
                    &Expr {
                        ty: tag.clone(),
                        kind: ExprKind::Int(1)
                    },
                    0
                )
                .is_err()
        );
        assert!(
            planner
                .scalar(
                    &binary(BinOp::Eq, variant(&tag, 0), variant(&other, 0), Ty::Bool),
                    0
                )
                .is_err()
        );
        assert!(
            planner
                .scalar(
                    &binary(BinOp::Lt, variant(&tag, 0), variant(&tag, 1), Ty::Bool),
                    0
                )
                .is_err()
        );
        assert!(
            planner
                .scalar(
                    &binary(BinOp::Add, variant(&tag, 0), variant(&tag, 1), tag.clone()),
                    0
                )
                .is_err()
        );
        assert!(
            planner
                .scalar(
                    &Expr {
                        ty: Ty::U64,
                        kind: ExprKind::Cast(Box::new(variant(&tag, 1)))
                    },
                    0
                )
                .is_err()
        );
        assert!(
            flatten(
                &Value::Enum {
                    name: "Other".into(),
                    variant: "Idle".into()
                },
                &tag
            )
            .is_err()
        );
        assert!(
            flatten(
                &Value::Enum {
                    name: "State".into(),
                    variant: "Absent".into()
                },
                &tag
            )
            .is_err()
        );

        let source = r#"
enum State{Idle,Ready,Done}
#[verified] #[total] fn main()->u64 ensures{result==42} {
 let unused:State=State::Ready;
 if unused==State::Idle {return 1;}
 let a:State=State::Idle;
 if a==State::Idle {return 42;} return 0;
}
"#;
        let program = rable_mir::lower(&rable_syntax::parse(source).unwrap()).unwrap();
        let mut malformed_tag = program.clone();
        let value = malformed_tag
            .functions
            .iter_mut()
            .flat_map(|f| &mut f.blocks)
            .flat_map(|b| &mut b.statements)
            .find_map(|s| match s {
                Statement::Assign { value, .. }
                    if matches!(value.kind, ExprKind::EnumVariant(1)) =>
                {
                    Some(value)
                }
                _ => None,
            })
            .unwrap();
        value.kind = ExprKind::EnumVariant(3);
        assert!(rable_logic::verify(&malformed_tag).verified.is_none());
        let mut conflicting = program;
        let local = conflicting
            .functions
            .iter_mut()
            .flat_map(|f| &mut f.locals)
            .find(|l| matches!(l.ty, Ty::Enum { .. }))
            .unwrap();
        let Ty::Enum { variants, .. } = &mut local.ty else {
            unreachable!()
        };
        variants.swap(0, 1);
        assert!(rable_logic::verify(&conflicting).verified.is_none());

        let p = proof(source);
        let (e, image) = candidate(&p).unwrap();
        observe(&p, &e, &image).unwrap();
        let mut changed_plan = e.machine.clone();
        let init = changed_plan
            .blocks
            .iter_mut()
            .flat_map(|b| &mut b.stages)
            .flat_map(|s| &mut s.fills)
            .find(|f| f.kind == CopyMachineFillKind::Immediate(1))
            .unwrap();
        let mut changed = image.clone();
        assert_eq!(changed[193 + init.start + 2], 1);
        changed[193 + init.start + 2] = 2;
        assert!(model_closed_o0_sum_copy_elf(&changed, FUEL, &e.machine, &e.guards).is_err());
        init.kind = CopyMachineFillKind::Immediate(2);
        // Paired machine byte+descriptor mutation still returns the same
        // scalar. The original independent source trace must reject it.
        let wrong = model_closed_o0_sum_copy_elf(&changed, FUEL, &changed_plan, &e.guards).unwrap();
        assert_eq!(wrong.elf.exit_arg, 42);
        assert!(compare_source(&p, &e.sites, &wrong).is_err());
        let reordered = proof(&source.replace("Idle,Ready,Done", "Idle,Done,Ready"));
        assert!(observe(&reordered, &e, &image).is_err());
    }
}

#[cfg(any(
    all(test, feature = "own-o0-nominal-call-emit"),
    feature = "own-o0-nominal-call-model"
))]
#[path = "nominal_call_emit.rs"]
pub(in crate::o0) mod nominal_call_emit;

#[cfg(feature = "own-o0-nominal-mixed-unified-model")]
pub use nominal_call_emit::{
    MixedNominalByValueRoute, OwnO0UnifiedMixedByValueModel, OwnO0UnifiedMixedByValueModelReport,
    model_experimental_own_o0_unified_mixed_byvalue,
};
#[cfg(feature = "own-o0-nominal-copy-locals-model")]
pub use nominal_call_emit::{
    NominalCopyLocalAssignment, NominalCopyPacketProfile, OwnO0NominalCopyLocalModel,
    OwnO0NominalCopyLocalModelReport, model_experimental_own_o0_nominal_copy_locals,
};
#[cfg(feature = "own-o0-nominal-mixed-build-admission-model")]
pub use nominal_call_emit::{
    OwnO0MixedBuildAdmissionModel, OwnO0MixedBuildAdmissionReport,
    model_experimental_own_o0_mixed_build_admission,
};
#[cfg(feature = "own-o0-nominal-mixed-build-output")]
pub use nominal_call_emit::{OwnO0MixedBuildArtifact, prepare_experimental_own_o0_mixed_build};
#[cfg(feature = "own-o0-nominal-mixed-byvalue-model")]
pub use nominal_call_emit::{
    OwnO0MixedNominalByValueModel, model_experimental_own_o0_mixed_nominal_byvalue,
};
#[cfg(feature = "own-o0-nominal-build-output")]
pub use nominal_call_emit::{OwnO0NominalBuildArtifact, prepare_experimental_own_o0_nominal_build};
#[cfg(feature = "own-o0-nominal-call-model")]
pub use nominal_call_emit::{
    OwnO0NominalCallModel, OwnO0NominalCallModelReport, model_experimental_own_o0_nominal_call,
};
#[cfg(feature = "own-o0-nominal-nonexec-publication")]
pub use nominal_call_emit::{
    OwnO0NominalNonexecutingArtifact, OwnO0NominalOutputDirectory,
    prepare_experimental_own_o0_nominal_nonexecuting,
};
#[cfg(feature = "own-o0-nominal-register-model")]
pub use nominal_call_emit::{
    OwnO0RegisterNominalCallModel, model_experimental_own_o0_register_nominal_call,
};
#[cfg(feature = "own-o0-nominal-unified-model")]
pub use nominal_call_emit::{
    OwnO0UnifiedNominalCallModel, OwnO0UnifiedNominalCallModelReport, UnifiedNominalModelRoute,
    model_experimental_own_o0_unified_nominal_call,
};
#[cfg(feature = "own-o0-nominal-unified-held-model")]
pub use nominal_call_emit::{
    OwnO0UnifiedNominalHeldModel, model_experimental_own_o0_unified_nominal_held,
};
#[cfg(feature = "own-o0-nominal-call-wide-model")]
pub use nominal_call_emit::{
    OwnO0WideNominalCallModel, OwnO0WideNominalCallModelReport,
    model_experimental_own_o0_wide_nominal_call,
};
