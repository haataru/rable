//! Conditional Copy body lowering directly from scoped FileFold proofs.
//! Separate root namespaces, exact contracts, full value staging and ranked
//! CFG must-flow. Source/stack metadata only; no machine admission.
use super::*;
#[cfg(any(test, feature = "own-o0-file-fold-model"))]
use crate::o0::{copy_call_abi::fold::FoldCallAbi, file_fold_callback_plan as fc};
use rable_mir::UnOp;
#[derive(Debug)]
pub(in super::super::super) enum ScalarNode<'p> {
    Projection(Region<'p>),
    Constant(u64),
    Unary {
        op: UnOp,
        operand: Box<Scalar<'p>>,
    },
    Binary {
        op: BinOp,
        left: Box<Scalar<'p>>,
        right: Box<Scalar<'p>>,
    },
    Cast(Box<Scalar<'p>>),
}
#[derive(Debug)]
pub(in super::super::super) struct Scalar<'p> {
    pub(in super::super::super) original: &'p Expr,
    pub(in super::super::super) kind: WordKind,
    pub(in super::super::super) node: ScalarNode<'p>,
    pub(in super::super::super) guard: Option<GuardSite>,
}
#[derive(Debug)]
pub(in super::super::super) enum FoldValue<'p> {
    Ordinary(Value<'p>),
    Construct {
        original: &'p Expr,
        shape: CopyShape<'p>,
        parts: Vec<(usize, FoldValue<'p>)>,
    },
    Projected {
        scalar: Scalar<'p>,
        shape: CopyShape<'p>,
    },
}
impl<'p> FoldValue<'p> {
    pub(in super::super::super) fn original(&self) -> &'p Expr {
        match self {
            Self::Ordinary(v) => v.original(),
            Self::Construct { original, .. } => original,
            Self::Projected { scalar, .. } => scalar.original,
        }
    }
    pub(in super::super::super) fn shape(&self) -> &CopyShape<'p> {
        match self {
            Self::Ordinary(v) => v.shape(),
            Self::Construct { shape, .. } => shape,
            Self::Projected { shape, .. } => shape,
        }
    }
    fn guards(&self) -> Vec<GuardSite> {
        match self {
            Self::Ordinary(v) => v.guards(),
            Self::Construct { parts, .. } => parts.iter().flat_map(|(_, v)| v.guards()).collect(),
            Self::Projected { scalar, .. } => scalar.guard.into_iter().collect(),
        }
    }
}
fn integer(k: WordKind) -> bool {
    matches!(k, WordKind::Integer { .. })
}
fn signed(k: WordKind) -> bool {
    matches!(
        k,
        WordKind::Integer {
            sign: crate::o0::word_width::Signedness::Signed,
            ..
        }
    )
}
fn bits(k: WordKind) -> R<i128> {
    match k {
        WordKind::Integer { width, .. } => Ok(i128::from(width.bits())),
        _ => Err(error("not integer word")),
    }
}
fn scalar<'p>(
    p: &mut Planner<'p, SelectedLocals<'p>>,
    e: &'p Expr,
    mut adjacent: Option<Adjacent<'p>>,
    depth: usize,
    scratch: usize,
) -> R<Scalar<'p>> {
    p.budget(depth)?;
    let kind = WordKind::from_ty(&e.ty).map_err(|why| error(&format!("scoped scalar: {why:?}")))?;
    let mut guard = None;
    let fits = |value: &Expr, ty: &Ty| Expr {
        ty: Ty::Bool,
        kind: ExprKind::Fits {
            ty: ty.clone(),
            value: Box::new(value.clone()),
        },
    };
    let lit = |v, ty: &Ty| Expr {
        ty: ty.clone(),
        kind: ExprKind::Int(v),
    };
    let binary = |op, a, b| Expr {
        ty: Ty::Bool,
        kind: ExprKind::Binary(op, Box::new(a), Box::new(b)),
    };
    let checked = |a: Option<Adjacent<'_>>, k, predicate: Expr| -> R<GuardSite> {
        let a = a.ok_or_else(|| error("scoped projection scalar missing exact adjacent guard"))?;
        if a.site.kind != k || *a.predicate != predicate {
            return Err(error("scoped projection scalar exact check differs"));
        }
        Ok(a.site)
    };
    let node = match &e.kind {
        ExprKind::Local(..) | ExprKind::Field(..) => {
            let mut guards = vec![];
            let r = p.projection(e, depth + 1, &mut adjacent, &mut guards)?;
            if !guards.is_empty() || r.shape.lanes() != [kind] {
                return Err(error("scoped projection exact scalar lane differs"));
            }
            ScalarNode::Projection(r)
        }
        ExprKind::Int(n) if integer(kind) => ScalarNode::Constant(
            kind.encode(MathValue::Integer(*n))
                .map_err(|why| error(&format!("scoped literal: {why:?}")))?,
        ),
        ExprKind::Bool(v) if kind == WordKind::Bool => ScalarNode::Constant(u64::from(*v)),
        ExprKind::Cast(x) => {
            let from = WordKind::from_ty(&x.ty).map_err(|_| error("cast input type"))?;
            if !integer(kind) || !integer(from) {
                return Err(error("scoped projected cast integer sort"));
            }
            guard = Some(checked(
                adjacent.take(),
                CheckKind::Overflow,
                fits(x, &e.ty),
            )?);
            ScalarNode::Cast(Box::new(scalar(p, x, None, depth + 1, scratch)?))
        }
        ExprKind::Unary(op, x) => {
            if x.ty != e.ty {
                return Err(error("scoped unary type"));
            }
            match op {
                UnOp::Not if kind == WordKind::Bool => {}
                UnOp::BitNot if integer(kind) => {}
                UnOp::Neg if signed(kind) => {
                    guard = Some(checked(
                        adjacent.take(),
                        CheckKind::Overflow,
                        fits(e, &e.ty),
                    )?)
                }
                _ => return Err(error("scoped unary op")),
            }
            ScalarNode::Unary {
                op: *op,
                operand: Box::new(scalar(p, x, None, depth + 1, scratch)?),
            }
        }
        ExprKind::Binary(op, l, r) => {
            let a = WordKind::from_ty(&l.ty).map_err(|_| error("scoped lhs type"))?;
            let b = WordKind::from_ty(&r.ty).map_err(|_| error("scoped rhs type"))?;
            match op {
                BinOp::Add | BinOp::Sub | BinOp::Mul if integer(kind) && a == kind && b == kind => {
                    guard = Some(checked(
                        adjacent.take(),
                        CheckKind::Overflow,
                        fits(e, &e.ty),
                    )?)
                }
                BinOp::Div | BinOp::Rem if integer(kind) && a == kind && b == kind => {
                    let mut pred = binary(BinOp::Ne, r.as_ref().clone(), lit(0, &r.ty));
                    if signed(kind) {
                        let min =
                            l.ty.integer_bounds()
                                .ok_or_else(|| error("signed projected division bound"))?
                                .0;
                        let pair = binary(
                            BinOp::And,
                            binary(BinOp::Eq, l.as_ref().clone(), lit(min, &l.ty)),
                            binary(BinOp::Eq, r.as_ref().clone(), lit(-1, &r.ty)),
                        );
                        pred = binary(
                            BinOp::And,
                            pred,
                            Expr {
                                ty: Ty::Bool,
                                kind: ExprKind::Unary(UnOp::Not, Box::new(pair)),
                            },
                        );
                    }
                    guard = Some(checked(adjacent.take(), CheckKind::Division, pred)?);
                }
                BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor
                    if integer(kind) && a == kind && b == kind => {}
                BinOp::Shl | BinOp::Shr if integer(kind) && a == kind && r.ty == Ty::U64 => {
                    guard = Some(checked(
                        adjacent.take(),
                        CheckKind::Shift,
                        binary(BinOp::Lt, r.as_ref().clone(), lit(bits(kind)?, &Ty::U64)),
                    )?)
                }
                BinOp::Eq | BinOp::Ne if kind == WordKind::Bool && a == b => {}
                BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
                    if kind == WordKind::Bool && a == b && integer(a) => {}
                _ => return Err(error("scoped projected binary outside first typed scope")),
            }
            let left = Box::new(scalar(p, l, None, depth + 1, scratch)?);
            let used = scratch
                .checked_add(1)
                .ok_or_else(|| error("scoped scalar scratch extent"))?;
            p.scalar_words = p.scalar_words.max(used);
            let right = Box::new(scalar(p, r, None, depth + 1, used)?);
            ScalarNode::Binary {
                op: *op,
                left,
                right,
            }
        }
        _ => return Err(error("scoped projected scalar outside first typed scope")),
    };
    Ok(Scalar {
        original: e,
        kind,
        node,
        guard,
    })
}
fn has_projection(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Field(..) | ExprKind::Index(..) => true,
        ExprKind::Cast(x) | ExprKind::Unary(_, x) => has_projection(x),
        ExprKind::Binary(_, a, b) => has_projection(a) || has_projection(b),
        _ => false,
    }
}
fn nested_projected(e: &Expr, depth: usize) -> R<bool> {
    if depth > MAX_DEPTH {
        return Err(error("scoped constructor projection depth"));
    }
    Ok(match &e.kind {
        ExprKind::Record(v) | ExprKind::Array(v) => {
            let mut found = false;
            for x in v {
                found |= nested_projected(x, depth + 1)?;
            }
            found
        }
        ExprKind::Binary(..) | ExprKind::Unary(..) | ExprKind::Cast(..) => has_projection(e),
        _ => false,
    })
}
fn fold_value<'p>(
    p: &mut Planner<'p, SelectedLocals<'p>>,
    e: &'p Expr,
    adjacent: Option<Adjacent<'p>>,
) -> R<FoldValue<'p>> {
    fold_value_at(p, e, adjacent, 0)
}
fn fold_value_at<'p>(
    p: &mut Planner<'p, SelectedLocals<'p>>,
    e: &'p Expr,
    adjacent: Option<Adjacent<'p>>,
    depth: usize,
) -> R<FoldValue<'p>> {
    p.budget(depth)?;
    // Only constructor containing actual field-scalar operation needs this
    // extra staged shape. Keep ordinary constructor path identical.
    if let ExprKind::Record(values) | ExprKind::Array(values) = &e.kind
        && nested_projected(e, depth)?
    {
        let shape = CopyShape::new(&e.ty)?;
        let count = match &e.ty {
            Ty::Record { fields, .. } => fields.len(),
            Ty::Array(_, n) => *n,
            _ => return Err(error("scoped constructor nominal shape")),
        };
        if count != values.len() {
            return Err(error("scoped constructor field count"));
        }
        p.stage_words = p.stage_words.max(shape.word_count());
        let mut parts = vec![];
        for (i, v) in values.iter().enumerate() {
            let q = if matches!(e.kind, ExprKind::Record(..)) {
                shape.field(i)?
            } else {
                shape.element(i)?
            };
            let part = fold_value_at(p, v, None, depth + 1)?;
            if part.shape().ty() != q.shape.ty()
                || part.shape().lanes() != q.shape.lanes()
                || !part.guards().is_empty()
            {
                return Err(error("scoped constructor exact field/guard differs"));
            }
            parts.push((q.offset, part));
        }
        return Ok(FoldValue::Construct {
            original: e,
            shape,
            parts,
        });
    }
    // Do not turn arbitrary failed planning into an alternate authority.
    // The only additional expression family is scalar arithmetic over
    // original field projections, with exact original Check metadata.
    if has_projection(e)
        && matches!(
            e.kind,
            ExprKind::Binary(..) | ExprKind::Unary(..) | ExprKind::Cast(..)
        )
    {
        let shape = CopyShape::new(&e.ty)?;
        if shape.word_count() != 1 {
            return Err(error("scoped projection scalar shape"));
        }
        p.stage_words = p.stage_words.max(1);
        let scalar = scalar(p, e, adjacent, 0, 0)?;
        Ok(FoldValue::Projected { scalar, shape })
    } else {
        Ok(FoldValue::Ordinary(value(p, e, adjacent)?))
    }
}
#[derive(Debug)]
pub(in super::super::super) enum FoldStep<'p, I> {
    Check {
        site: GuardSite,
        predicate: &'p Expr,
    },
    Assign {
        destination: Region<'p>,
        value: FoldValue<'p>,
        destination_bound: Option<GuardSite>,
    },
    Call {
        ordinal: usize,
        callee: I,
        destination: Region<'p>,
        actuals: Vec<FoldValue<'p>>,
    },
}
#[derive(Debug)]
pub(in super::super::super) enum FoldTail<'p> {
    Jump(usize),
    Branch {
        condition: FoldValue<'p>,
        yes: usize,
        no: usize,
    },
    Return(FoldValue<'p>),
    Trap,
}
fn edges(t: &FoldTail<'_>) -> Vec<usize> {
    match t {
        FoldTail::Jump(n) => vec![*n],
        FoldTail::Branch { yes, no, .. } if yes == no => vec![*yes],
        FoldTail::Branch { yes, no, .. } => vec![*yes, *no],
        _ => vec![],
    }
}
#[derive(Debug)]
pub(in super::super::super) struct FoldBlock<'p, I> {
    pub(in super::super::super) steps: Vec<FoldStep<'p, I>>,
    pub(in super::super::super) tail: FoldTail<'p>,
}
#[derive(Debug)]
pub(in super::super::super) struct Rank<'p> {
    pub(in super::super::super) block: usize,
    pub(in super::super::super) decreases: &'p Expr,
    pub(in super::super::super) invariants: &'p [Expr],
    pub(in super::super::super) backedges: Vec<usize>,
}
#[derive(Debug)]
pub(in super::super::super) struct FoldBody<'p, I> {
    pub(in super::super::super) identity: I,
    pub(in super::super::super) source: &'p Function,
    pub(in super::super::super) locals: SelectedLocals<'p>,
    pub(in super::super::super) stage_words: usize,
    pub(in super::super::super) scalar_words: usize,
    pub(in super::super::super) blocks: Vec<FoldBlock<'p, I>>,
    pub(in super::super::super) ranks: Vec<Rank<'p>>,
    pub(in super::super::super) initialized: Vec<Option<BTreeSet<usize>>>,
}
#[cfg(any(test, feature = "own-o0-file-fold-model"))]
struct Scope<'a, 'p> {
    plan: &'a fc::Plan<'p>,
    graph: &'a fc::Graph<'p>,
    namespace: fc::Namespace,
}
#[cfg(any(test, feature = "own-o0-file-fold-model"))]
impl Scope<'_, '_> {
    fn dead(&self, f: &Function, b: usize) -> bool {
        match self.namespace {
            fc::Namespace::Fold => self.plan.fold_abi().block_unreachable(&f.name, b),
            fc::Namespace::Formatter => self
                .plan
                .report_abi()
                .unwrap()
                .formatter_block_unreachable(&f.name, b),
        }
    }
    fn checked(&self, f: &Function, id: u32) -> bool {
        match self.namespace {
            fc::Namespace::Fold => self.plan.fold_abi().check_proved(&f.name, id),
            fc::Namespace::Formatter => self
                .plan
                .report_abi()
                .unwrap()
                .formatter_check_proved(&f.name, id),
        }
    }
}
#[cfg(any(test, feature = "own-o0-file-fold-model"))]
fn contract_scratch(f: &fc::Frame<'_>) -> R<usize> {
    fn need(p: &fc::Predicate) -> usize {
        match p {
            fc::Predicate::Compare { lhs, rhs, .. } => 1.max(need(lhs)).max(1 + need(rhs)),
            fc::Predicate::And(a, b) | fc::Predicate::Or(a, b) => need(a).max(need(b)),
            fc::Predicate::Not(a) => need(a),
            _ => 0,
        }
    }
    f.contracts
        .iter()
        .map(|c| {
            c.predicate
                .as_ref()
                .map(need)
                .ok_or_else(|| error("scoped requires outside exact supported predicate"))
        })
        .try_fold(0, |n, v| v.map(|v| n.max(v)))
}

/// Only internal adapters to the original sealed conditional proof provide
/// this view. The shared body lowering still inspects every stored statement,
/// full nominal value, proved check, and rank in the original source.
pub(super) trait BodyScope<'p> {
    type Identity: Copy + Eq;
    fn frame(&self, id: usize) -> R<(Self::Identity, &'p Function)>;
    fn checked(&self, f: &Function, id: u32) -> bool;
    fn dead(&self, f: &Function, b: usize) -> bool;
    fn contract_scratch(&self, id: usize) -> R<usize>;
    fn call_count(&self) -> usize;
    fn call(&self, ordinal: usize) -> R<CallView<'p, Self::Identity>>;
    fn rank(&self, id: usize, block: usize) -> R<(&'p Expr, &'p [Expr])>;
}
#[derive(Clone, Copy)]
pub(super) struct CallView<'p, I> {
    pub(super) caller: I,
    pub(super) caller_id: usize,
    pub(super) callee: I,
    pub(super) target: &'p Function,
    pub(super) block: usize,
    pub(super) statement: usize,
    pub(super) live: bool,
    pub(super) destination: usize,
    pub(super) arguments: &'p [Expr],
    pub(super) requires: &'p [Expr],
}
#[cfg(any(test, feature = "own-o0-file-fold-model"))]
impl<'p> BodyScope<'p> for Scope<'_, 'p> {
    type Identity = fc::Identity;
    fn frame(&self, id: usize) -> R<(Self::Identity, &'p Function)> {
        let f = self
            .graph
            .frames
            .get(&id)
            .ok_or_else(|| error("scoped original body missing"))?;
        if f.identity.source != id
            || f.identity.namespace != self.namespace
            || self
                .graph
                .program
                .functions
                .get(id)
                .is_none_or(|src| !std::ptr::eq(src, f.source))
        {
            return Err(error("scoped original body identity"));
        }
        Ok((f.identity, f.source))
    }
    fn checked(&self, f: &Function, id: u32) -> bool {
        Scope::checked(self, f, id)
    }
    fn dead(&self, f: &Function, b: usize) -> bool {
        Scope::dead(self, f, b)
    }
    fn contract_scratch(&self, id: usize) -> R<usize> {
        contract_scratch(
            self.graph
                .frames
                .get(&id)
                .ok_or_else(|| error("scoped original body missing"))?,
        )
    }
    fn call_count(&self) -> usize {
        self.graph.calls.len()
    }
    fn call(&self, ordinal: usize) -> R<CallView<'p, Self::Identity>> {
        let c = self
            .graph
            .calls
            .get(ordinal)
            .ok_or_else(|| error("scoped original call ordinal"))?;
        let (identity, target) = self.frame(c.callee.source)?;
        let (caller, _) = self.frame(c.caller.source)?;
        if identity != c.callee || caller != c.caller {
            return Err(error("scoped original call source identity"));
        }
        Ok(CallView {
            caller: c.caller,
            caller_id: c.caller.source,
            callee: c.callee,
            target,
            block: c.block,
            statement: c.statement,
            live: c.live,
            destination: c.destination,
            arguments: c.arguments,
            requires: c.requires,
        })
    }
    fn rank(&self, id: usize, block: usize) -> R<(&'p Expr, &'p [Expr])> {
        let cut = self
            .graph
            .frames
            .get(&id)
            .and_then(|f| f.loop_cuts.iter().find(|c| c.block == block))
            .ok_or_else(|| error("scoped original rank cut absent"))?;
        Ok((cut.decreases, cut.invariants))
    }
}

pub(super) fn body<'p, S: BodyScope<'p>>(scope: &S, id: usize) -> R<FoldBody<'p, S::Identity>> {
    let (identity, source) = scope.frame(id)?;
    if source.blocks.len() > MAX_BLOCKS {
        return Err(error("scoped original body identity"));
    }

    let mut p = Planner {
        source,
        locals: SelectedLocals::new(source)?,
        stage_words: 0,
        scalar_words: 0,
        nodes: 0,
    };
    let mut blocks = vec![];
    let mut checks = BTreeSet::new();
    for (bid, b) in source.blocks.iter().enumerate() {
        let dead = scope.dead(source, bid);
        let mut steps = vec![];
        let mut adjacent = None;
        for (index, s) in b.statements.iter().enumerate() {
            p.budget(0)?;
            match s {
                Statement::Check {
                    id,
                    kind,
                    predicate,
                    ..
                } => {
                    if !checks.insert(*id)
                        || predicate.ty != Ty::Bool
                        || (!dead && !scope.checked(source, *id))
                    {
                        return Err(error("scoped original Check not proved"));
                    }
                    let site = GuardSite {
                        block: bid,
                        statement: index,
                        id: *id,
                        kind: *kind,
                    };
                    adjacent = Some(Adjacent { site, predicate });
                    if !dead {
                        steps.push(FoldStep::Check { site, predicate });
                    }
                }
                Statement::Assign { place, value: e } => {
                    let mut guard = adjacent.take();
                    let (destination, destination_bound) = p.place(place, &mut guard)?;
                    let value = fold_value(&mut p, e, guard)?;
                    if destination.shape.ty() != value.shape().ty() {
                        return Err(error("scoped original assign nominal type"));
                    }
                    if !dead {
                        steps.push(FoldStep::Assign {
                            destination,
                            value,
                            destination_bound,
                        });
                    }
                }
                Statement::Call {
                    function,
                    args,
                    dest,
                } => {
                    let mut found = None;
                    for ordinal in 0..scope.call_count() {
                        let c = scope.call(ordinal)?;
                        if (c.caller_id, c.block, c.statement) == (id, bid, index)
                            && found.replace((ordinal, c)).is_some()
                        {
                            return Err(error("scoped duplicate stored call"));
                        }
                    }
                    let (ordinal, c) = found.ok_or_else(|| error("scoped stored call absent"))?;
                    let target = c.target;
                    if c.caller != identity
                        || c.live == dead
                        || c.destination != *dest
                        || !std::ptr::eq(c.arguments, args.as_slice())
                        || !std::ptr::eq(c.requires, target.requires.as_slice())
                        || *function != target.name
                        || target.params.len() != args.len()
                    {
                        return Err(error("scoped stored call identity"));
                    }
                    let destination = p.local(*dest)?;
                    if destination.shape.ty() != &target.ret {
                        return Err(error("scoped call destination nominal type"));
                    }
                    adjacent.take();
                    let actuals = args
                        .iter()
                        .zip(&target.params)
                        .map(|(arg, &local)| {
                            let v = fold_value(&mut p, arg, None)?;
                            if target
                                .locals
                                .get(local)
                                .is_none_or(|l| l.mutable || &l.ty != v.shape().ty())
                            {
                                return Err(error("scoped call exact formal"));
                            }
                            Ok(v)
                        })
                        .collect::<R<Vec<_>>>()?;
                    if !dead {
                        steps.push(FoldStep::Call {
                            ordinal,
                            callee: c.callee,
                            destination,
                            actuals,
                        });
                    }
                }
            }
        }
        let tail = match &b.terminator {
            Terminator::Goto(to) if *to < source.blocks.len() => FoldTail::Jump(*to),
            Terminator::Branch {
                condition,
                then_block,
                else_block,
            } if *then_block < source.blocks.len() && *else_block < source.blocks.len() => {
                let condition = fold_value(&mut p, condition, adjacent.take())?;
                if condition.shape().ty() != &Ty::Bool {
                    return Err(error("scoped branch Bool"));
                }
                FoldTail::Branch {
                    condition,
                    yes: *then_block,
                    no: *else_block,
                }
            }
            Terminator::Return(e) => {
                let v = fold_value(&mut p, e, adjacent.take())?;
                if v.shape().ty() != &source.ret {
                    return Err(error("scoped return nominal type"));
                }
                FoldTail::Return(v)
            }
            Terminator::Unreachable if dead => FoldTail::Trap,
            _ => return Err(error("scoped original terminator unsupported")),
        };
        blocks.push(FoldBlock {
            steps,
            tail: if dead { FoldTail::Trap } else { tail },
        });
    }
    let mut body = FoldBody {
        identity,
        source,
        locals: p.locals,
        stage_words: p.stage_words,
        scalar_words: p.scalar_words.max(scope.contract_scratch(id)?),
        blocks,
        ranks: vec![],
        initialized: vec![],
    };
    flow(scope, id, &mut body)?;
    Ok(body)
}
type Set = BTreeSet<usize>;
fn root<'p, I>(b: &FoldBody<'p, I>, id: usize) -> R<Region<'p>> {
    let r = b.locals.local(id)?;
    Ok(Region {
        local: id,
        first_word: r.first_word(),
        shape: r.shape().clone(),
        path: vec![],
        whole: true,
    })
}
fn projection<'p, I>(b: &FoldBody<'p, I>, e: &Expr, depth: usize) -> R<Region<'p>> {
    if depth > MAX_DEPTH {
        return Err(error("scoped projection depth"));
    }
    let r = match &e.kind {
        ExprKind::Local(id) => root(b, *id)?,
        ExprKind::Field(base, index) => projection(b, base, depth + 1)?.field(*index)?,
        ExprKind::Index(base, index) => {
            projection(b, base, depth + 1)?.element(literal_index(index)?)?
        }
        _ => return Err(error("scoped original projection root")),
    };
    if r.shape.ty() != &e.ty {
        return Err(error("scoped original exact projection type"));
    }
    Ok(r)
}
fn place<'p, I>(b: &FoldBody<'p, I>, p: &Place) -> R<Region<'p>> {
    let fields = |local, path: &[usize]| -> R<Region<'p>> {
        let mut r = root(b, local)?;
        for &field in path {
            r = r.field(field)?;
        }
        Ok(r)
    };
    match p {
        Place::Local(id) => root(b, *id),
        Place::Field { local, path } => fields(*local, path),
        Place::Index { local, index } => root(b, *local)?.element(literal_index(index)?),
        Place::FieldIndex { local, path, index } => {
            fields(*local, path)?.element(literal_index(index)?)
        }
        _ => Err(error("scoped original place unsupported")),
    }
}
fn scalar_read<I>(b: &FoldBody<'_, I>, s: &Scalar<'_>, init: &Set) -> R<()> {
    if WordKind::from_ty(&s.original.ty).ok() != Some(s.kind) {
        return Err(error("scoped scalar original kind"));
    }
    match (&s.node, &s.original.kind) {
        (ScalarNode::Projection(r), _) => {
            if !init.contains(&r.local)
                || !same_region(&projection(b, s.original, 0)?, r)
                || r.shape.lanes() != [s.kind]
            {
                return Err(error(
                    "scoped projection read before whole root or wrong nominal role",
                ));
            }
            rebind_region(&b.locals, r)?;
        }
        (ScalarNode::Constant(bits), ExprKind::Int(n))
            if s.kind.encode(MathValue::Integer(*n)).ok() == Some(*bits) => {}
        (ScalarNode::Constant(bits), ExprKind::Bool(v))
            if s.kind == WordKind::Bool && *bits == u64::from(*v) => {}
        (ScalarNode::Cast(a), ExprKind::Cast(e)) if std::ptr::eq(a.original, e.as_ref()) => {
            scalar_read(b, a, init)?
        }
        (ScalarNode::Unary { op, operand }, ExprKind::Unary(o, e))
            if op == o && std::ptr::eq(operand.original, e.as_ref()) =>
        {
            scalar_read(b, operand, init)?
        }
        (ScalarNode::Binary { op, left, right }, ExprKind::Binary(o, a, c))
            if op == o
                && std::ptr::eq(left.original, a.as_ref())
                && std::ptr::eq(right.original, c.as_ref()) =>
        {
            scalar_read(b, left, init)?;
            scalar_read(b, right, init)?;
        }
        _ => return Err(error("scoped scalar original expression rebind")),
    }
    Ok(())
}
fn read<I>(b: &FoldBody<'_, I>, v: &FoldValue<'_>, init: &Set) -> R<()> {
    if v.shape().ty() != &v.original().ty || v.shape().word_count() > b.stage_words {
        return Err(error("scoped staged original result extent"));
    }
    match v {
        FoldValue::Ordinary(Value::Staged { stage, .. }) => {
            validate_stage_banks(&b.locals, b.stage_words, b.scalar_words, stage, init)
        }
        FoldValue::Ordinary(Value::WidenProjection {
            original,
            from,
            source_kind,
            target_kind,
            shape,
            ..
        }) => {
            let ExprKind::Cast(e) = &original.kind else {
                return Err(error("scoped widening original cast"));
            };
            total_widen(*source_kind, *target_kind)?;
            if !init.contains(&from.local)
                || !same_region(&projection(b, e, 0)?, from)
                || from.shape.lanes() != [*source_kind]
                || shape.lanes() != [*target_kind]
            {
                return Err(error("scoped widening exact original lane"));
            }
            rebind_region(&b.locals, from)
        }
        FoldValue::Construct {
            original,
            shape,
            parts,
        } => {
            let (values, record) = match &original.kind {
                ExprKind::Record(v) => (v, true),
                ExprKind::Array(v) => (v, false),
                _ => return Err(error("scoped constructor source differs")),
            };
            if values.len() != parts.len() {
                return Err(error("scoped constructor parts extent"));
            }
            let mut cursor = 0;
            for (i, ((to, part), source)) in parts.iter().zip(values).enumerate() {
                let p = if record {
                    shape.field(i)?
                } else {
                    shape.element(i)?
                };
                if *to != cursor
                    || *to != p.offset
                    || !std::ptr::eq(part.original(), source)
                    || part.shape().ty() != p.shape.ty()
                    || part.shape().lanes() != p.shape.lanes()
                    || !part.guards().is_empty()
                {
                    return Err(error("scoped constructor exact projected part geometry"));
                }
                read(b, part, init)?;
                cursor += part.shape().word_count();
            }
            if cursor != shape.word_count() {
                return Err(error("scoped constructor not fully staged"));
            }
            Ok(())
        }
        FoldValue::Projected { scalar, shape } => {
            if shape.lanes() != [scalar.kind] {
                return Err(error("scoped projected result shape"));
            }
            scalar_read(b, scalar, init)
        }
    }
}
fn must(
    live: &Set,
    entry: usize,
    pred: &[Vec<usize>],
    top: &Set,
    seed: &Set,
    generated: &[Set],
) -> R<Vec<Option<Set>>> {
    if !seed.is_subset(top) || generated.iter().any(|g| !g.is_subset(top)) {
        return Err(error("scoped must-flow domain"));
    }
    let mut states = vec![None; pred.len()];
    for &b in live {
        states[b] = Some(if b == entry {
            seed.clone()
        } else {
            top.clone()
        });
    }
    let max = live
        .len()
        .checked_mul(top.len() + 1)
        .ok_or_else(|| error("scoped flow budget"))?;
    for _ in 0..=max {
        let old = states.clone();
        let mut changed = false;
        for &b in live {
            if b == entry {
                continue;
            }
            let mut next = top.clone();
            if pred[b].is_empty() {
                return Err(error("scoped live block without predecessor"));
            }
            for &p in &pred[b] {
                let mut out = old[p]
                    .clone()
                    .ok_or_else(|| error("scoped predecessor state"))?;
                out.extend(&generated[p]);
                next.retain(|v| out.contains(v));
            }
            let prior = old[b].as_ref().unwrap();
            if !next.is_subset(prior) {
                return Err(error("scoped non-monotone must-flow"));
            }
            changed |= &next != prior;
            states[b] = Some(next);
        }
        if !changed {
            return Ok(states);
        }
    }
    Err(error("scoped must-flow convergence bound"))
}
fn flow<'p, S: BodyScope<'p>>(
    scope: &S,
    source_id: usize,
    b: &mut FoldBody<'p, S::Identity>,
) -> R<()> {
    let n = b.blocks.len();
    let source = b.source;
    let live = (0..n)
        .filter(|id| !scope.dead(source, *id))
        .collect::<Set>();
    if !live.contains(&source.entry) {
        return Err(error("scoped entry proof-dead"));
    }
    let mut succ = vec![vec![]; n];
    let mut pred = vec![vec![]; n];
    let mut generated = vec![Set::new(); n];
    for (id, block) in b.blocks.iter().enumerate() {
        if !live.contains(&id) {
            if !matches!(block.tail, FoldTail::Trap) || !block.steps.is_empty() {
                return Err(error("scoped exact dead block differs"));
            }
            continue;
        }
        if matches!(block.tail, FoldTail::Trap) {
            return Err(error("scoped live trap"));
        }
        for to in edges(&block.tail) {
            if to >= n {
                return Err(error("scoped edge outside body"));
            }
            if live.contains(&to) {
                succ[id].push(to);
                pred[to].push(id);
            }
        }
        for s in &block.steps {
            match s {
                FoldStep::Assign { destination, .. } | FoldStep::Call { destination, .. }
                    if destination.whole =>
                {
                    generated[id].insert(destination.local);
                }
                _ => {}
            }
        }
    }
    if !pred[source.entry].is_empty() {
        return Err(error("scoped root entry backedge"));
    }
    let mut seen = Set::new();
    let mut queue = vec![source.entry];
    while let Some(id) = queue.pop() {
        if seen.insert(id) {
            queue.extend(&succ[id]);
        }
    }
    if seen != live {
        return Err(error("scoped disconnected live CFG"));
    }
    let dom_gen = (0..n)
        .map(|id| {
            if live.contains(&id) {
                Set::from([id])
            } else {
                Set::new()
            }
        })
        .collect::<Vec<_>>();
    let dom_in = must(&live, source.entry, &pred, &live, &Set::new(), &dom_gen)?;
    let mut backedges = BTreeSet::new();
    for &id in &live {
        let mut d = dom_in[id].clone().unwrap();
        d.insert(id);
        for &to in &succ[id] {
            if d.contains(&to) {
                backedges.insert((id, to));
            }
        }
    }
    // Only natural ranked edges may be removed; the remaining graph must
    // be acyclic. Original conditional totality supplies rank proof, never
    // a fabricated numeric trip bound or machine evaluation of ghost rank.
    let mut indegree = vec![0usize; n];
    for &id in &live {
        for &to in &succ[id] {
            if !backedges.contains(&(id, to)) {
                indegree[to] += 1;
            }
        }
    }
    let mut q = VecDeque::from_iter(live.iter().copied().filter(|id| indegree[*id] == 0));
    let mut count = 0;
    while let Some(id) = q.pop_front() {
        count += 1;
        for &to in &succ[id] {
            if !backedges.contains(&(id, to)) {
                indegree[to] -= 1;
                if indegree[to] == 0 {
                    q.push_back(to);
                }
            }
        }
    }
    if count != live.len() {
        return Err(error("scoped irreducible or unranked live cycle"));
    }

    let mut ranks = vec![];
    for (id, block) in source.blocks.iter().enumerate() {
        let returning = backedges
            .iter()
            .filter_map(|(from, to)| (*to == id).then_some(*from))
            .collect::<Vec<_>>();
        let Some(decreases) = &block.decreases else {
            if !returning.is_empty() {
                return Err(error("scoped backedge lacks original rank"));
            }
            continue;
        };
        let (cut_decreases, cut_invariants) = scope.rank(source_id, id)?;
        if !std::ptr::eq(cut_decreases, decreases)
            || !std::ptr::eq(cut_invariants, block.invariants.as_slice())
            || !decreases.ty.is_integer()
            || block.invariants.is_empty()
            || block.invariants.iter().any(|e| e.ty != Ty::Bool)
            || (!live.contains(&id) && !returning.is_empty())
        {
            return Err(error("scoped original rank/invariant differs"));
        }
        ranks.push(Rank {
            block: id,
            decreases,
            invariants: &block.invariants,
            backedges: returning,
        });
    }
    let seed = source.params.iter().copied().collect::<Set>();
    if seed.len() != source.params.len()
        || seed
            .iter()
            .any(|i| source.locals.get(*i).is_none_or(|l| l.mutable))
    {
        return Err(error("scoped original formal initialization"));
    }
    let initialized = must(
        &live,
        source.entry,
        &pred,
        &(0..source.locals.len()).collect(),
        &seed,
        &generated,
    )?;
    for &id in &live {
        let mut state = initialized[id].clone().unwrap();
        let orig = &source.blocks[id];
        let block = &b.blocks[id];
        if orig.statements.len() != block.steps.len() {
            return Err(error("scoped exact statement extent"));
        }
        let mut adjacent = None;
        for (index, (s, old)) in block.steps.iter().zip(&orig.statements).enumerate() {
            match (s, old) {
                (
                    FoldStep::Check { site, predicate },
                    Statement::Check {
                        id: check,
                        kind,
                        predicate: e,
                        ..
                    },
                ) if site.id == *check
                    && site.kind == *kind
                    && site.block == id
                    && site.statement == index
                    && std::ptr::eq(*predicate, e)
                    && scope.checked(source, *check) =>
                {
                    adjacent = Some(*site)
                }
                (
                    FoldStep::Assign {
                        destination,
                        value,
                        destination_bound,
                    },
                    Statement::Assign { place: p, value: e },
                ) if std::ptr::eq(value.original(), e) => {
                    if !same_region(&place(b, p)?, destination) {
                        return Err(error("scoped assignment exact nominal place differs"));
                    }
                    read(b, value, &state)?;
                    rebind_region(&b.locals, destination)?;
                    let mut guards = value.guards();
                    guards.extend(destination_bound);
                    check_guards(guards, adjacent.take())?;
                    if destination.whole {
                        state.insert(destination.local);
                    } else if !state.contains(&destination.local) {
                        return Err(error("scoped partial write before whole root"));
                    }
                }
                (
                    FoldStep::Call {
                        ordinal,
                        callee,
                        destination,
                        actuals,
                    },
                    Statement::Call { dest, args, .. },
                ) => {
                    let c = scope.call(*ordinal)?;
                    if c.caller != b.identity
                        || c.callee != *callee
                        || c.block != id
                        || c.statement != index
                        || !c.live
                        || c.destination != *dest
                        || destination.local != *dest
                        || !destination.whole
                        || actuals.len() != args.len()
                    {
                        return Err(error("scoped call exact source identity"));
                    }
                    for (v, e) in actuals.iter().zip(args) {
                        if !std::ptr::eq(v.original(), e) || !v.guards().is_empty() {
                            return Err(error("scoped call exact argument/guard"));
                        }
                        read(b, v, &state)?;
                    }
                    rebind_region(&b.locals, destination)?;
                    adjacent.take();
                    state.insert(*dest);
                }
                _ => return Err(error("scoped body/statement rebind")),
            }
        }
        let mut expected = initialized[id].clone().unwrap();
        expected.extend(&generated[id]);
        if state != expected {
            return Err(error("scoped fixed point transfer"));
        }
        match (&block.tail, &orig.terminator) {
            (FoldTail::Jump(to), Terminator::Goto(old)) if to == old => {}
            (
                FoldTail::Branch { condition, yes, no },
                Terminator::Branch {
                    condition: e,
                    then_block,
                    else_block,
                },
            ) if yes == then_block && no == else_block && std::ptr::eq(condition.original(), e) => {
                read(b, condition, &state)?;
                check_guards(condition.guards(), adjacent.take())?;
            }
            (FoldTail::Return(v), Terminator::Return(e)) if std::ptr::eq(v.original(), e) => {
                read(b, v, &state)?;
                check_guards(v.guards(), adjacent.take())?;
            }
            _ => return Err(error("scoped body terminator rebind")),
        }
    }
    b.ranks = ranks;
    b.initialized = initialized;
    Ok(())
}
#[derive(Debug)]
#[cfg(any(test, feature = "own-o0-file-fold-model"))]
pub(in super::super::super) struct GraphBody<'p> {
    pub(in super::super::super) bodies: BTreeMap<usize, FoldBody<'p, fc::Identity>>,
    pub(in super::super::super) abi: FoldCallAbi<'p>,
}
#[derive(Debug)]
#[cfg(any(test, feature = "own-o0-file-fold-model"))]
pub(in super::super::super) struct Plan<'p> {
    pub(in super::super::super) original: fc::Plan<'p>,
    pub(in super::super::super) fold: GraphBody<'p>,
    pub(in super::super::super) formatter: Option<GraphBody<'p>>,
    /// Original driver scratch plus largest callback activation chain. Actual caller frame and outgoing stack metadata still required at machine link.
    pub(in super::super::super) scratch_plus_chain: usize,
}
#[cfg(any(test, feature = "own-o0-file-fold-model"))]
fn graph<'p>(scope: Scope<'_, 'p>) -> R<GraphBody<'p>> {
    let mut bodies = BTreeMap::new();
    let mut scratch = BTreeMap::new();
    for &id in scope.graph.frames.keys() {
        let b = body(&scope, id)?;
        scratch.insert(
            id,
            b.stage_words
                .checked_add(b.scalar_words)
                .ok_or_else(|| error("scoped stage+scratch extent"))?,
        );
        bodies.insert(id, b);
    }
    let abi = FoldCallAbi::build(scope.plan, scope.namespace, &scratch)?;
    for (&id, b) in &bodies {
        let frame = &abi.frames[&id];
        for i in 0..b.source.locals.len() {
            let l = b.locals.local(i)?;
            let bank = frame.local_bank(i)?;
            if l.first_word() != bank.first()
                || l.shape().word_count() != bank.count()
                || l.shape().ty() != frame.local_shape(i)?.ty()
                || l.shape().lanes() != frame.local_shape(i)?.lanes()
            {
                return Err(error("scoped exact logical/physical frame mismatch"));
            }
        }
        for i in 0..scratch[&id] {
            if frame.scratch(i)?.displacement() != -8 * ((b.locals.words() + i + 1) as i32) {
                return Err(error("scoped stage/scratch physical role"));
            }
        }
    }
    Ok(GraphBody { bodies, abi })
}
#[cfg(any(test, feature = "own-o0-file-fold-model"))]
pub(in super::super::super) fn prepare(source: fc::Source<'_>) -> R<Plan<'_>> {
    let original = fc::prepare(source)?;
    let fold = graph(Scope {
        plan: &original,
        graph: &original.fold,
        namespace: fc::Namespace::Fold,
    })?;
    let formatter = original
        .formatter
        .as_ref()
        .map(|g| {
            graph(Scope {
                plan: &original,
                graph: g,
                namespace: fc::Namespace::Formatter,
            })
        })
        .transpose()?;
    let driver_scratch = original
        .report_scratch
        .map_or(original.scratch.slot_bytes, |r| r.slot_bytes) as usize;
    let chain = fold
        .abi
        .chain_bytes
        .max(formatter.as_ref().map_or(0, |f| f.abi.chain_bytes));
    let scratch_plus_chain = driver_scratch
        .checked_add(chain)
        .filter(|n| *n <= 32768)
        .ok_or_else(|| error("scoped driver scratch plus callback chain exceeds private bound"))?;
    Ok(Plan {
        original,
        fold,
        formatter,
        scratch_plus_chain,
    })
}
#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::file_fold::{verify_fixed_file_fold, verify_fixed_file_fold_report};
    use rable_mir::pure_file_fold::{lower_report_standalone, lower_standalone};
    const SOURCE: &str = include_str!("../../../../../../examples/bounded-file-fold/main.rb");
    const FORMATTER: &str = r#"struct Report{lo:u64,hi:u64,used:u64}
#[verified] #[total] fn report_digit(check:u64)->u64 ensures{result<=9}{return check%10;}
#[verified] #[total] fn fold_report(s:State)->Report {let lo:u64=2322221545502373235;let hi:u64=729628681037160496+report_digit(s.check);if s.count==0{return new Report{lo:lo,hi:hi,used:0};}if s.count>256{return new Report{lo:lo,hi:hi,used:9};}return new Report{lo:lo,hi:hi,used:16};}"#;
    #[test]
    fn original_fold_all_bodies_exact_payload_rank_and_stack() {
        let pure = lower_standalone(&rable_syntax::parse(SOURCE).unwrap()).unwrap();
        let p = verify_fixed_file_fold(&pure, 4096).unwrap();
        let plan = prepare(fc::Source::Fold(&p)).unwrap();
        let roots = plan.original.fold_abi().roots();
        assert_eq!(plan.fold.abi.namespace, fc::Namespace::Fold);
        assert!(plan.formatter.is_none());
        assert!(
            plan.scratch_plus_chain
                >= plan.fold.abi.chain_bytes + plan.original.scratch.slot_bytes as usize
        );
        assert_eq!(plan.fold.bodies.len(), plan.original.fold.frames.len());
        assert_eq!(plan.fold.abi.sites.len(), plan.original.fold.calls.len());
        assert!(plan.fold.abi.depth >= 2 && plan.fold.abi.chain_bytes <= 32768);
        assert!(plan.fold.abi.stack_arguments.is_empty());
        for body in plan.fold.bodies.values() {
            assert!(std::ptr::eq(
                body.source,
                plan.original.fold.frames[&body.identity.source].source
            ));
            assert_eq!(body.initialized.len(), body.blocks.len());
            for rank in &body.ranks {
                assert!(std::ptr::eq(
                    rank.decreases,
                    body.source.blocks[rank.block].decreases.as_ref().unwrap()
                ));
                assert!(std::ptr::eq(
                    rank.invariants,
                    body.source.blocks[rank.block].invariants.as_slice()
                ));
            }
        }
        assert!(
            plan.fold
                .bodies
                .values()
                .any(|b| b.ranks.iter().any(|r| !r.backedges.is_empty()))
        );
        assert!(
            matches!(plan.fold.abi.frames[&roots.init].result_kind(),crate::o0::copy_call_abi::ReturnKind::Hidden(s) if s.word_count()==2)
        );
        assert!(
            matches!(plan.fold.abi.frames[&roots.step].result_kind(),crate::o0::copy_call_abi::ReturnKind::Hidden(s) if s.word_count()==2)
        );
        assert!(matches!(
            plan.fold.abi.frames[&roots.finish].result_kind(),
            crate::o0::copy_call_abi::ReturnKind::Scalar(_)
        ));
    }
    #[test]
    fn separate_report_scoped_aggregate_and_source_call_witnesses() {
        let src = format!("{SOURCE}\n{FORMATTER}");
        let pure = lower_report_standalone(&rable_syntax::parse(&src).unwrap()).unwrap();
        let p = verify_fixed_file_fold_report(&pure, 4096).unwrap();
        let plan = prepare(fc::Source::Report(&p)).unwrap();
        let formatter = plan.formatter.as_ref().unwrap();
        let original = plan.original.formatter.as_ref().unwrap();
        assert_eq!(formatter.abi.namespace, fc::Namespace::Formatter);
        assert_eq!(formatter.abi.sites.len(), original.calls.len());
        for (c, o) in formatter.abi.sites.iter().zip(&original.calls) {
            assert_eq!(
                (c.caller, c.callee, c.block, c.statement, c.destination),
                (
                    o.caller.source,
                    o.callee.source,
                    o.block,
                    o.statement,
                    o.destination
                )
            );
        }
        let root = original.roots[0].1;
        assert_eq!(root.symbol(), "rable_format_fn_0");
        assert!(
            matches!(formatter.abi.frames[&root.source].result_kind(),crate::o0::copy_call_abi::ReturnKind::Hidden(s) if s.word_count()==3)
        );
    }
}
