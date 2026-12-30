//! Source-only conditional aggregate roots for the exact existing file fold
//! and separate formatter proof views. Retain original source IDs, ABI lanes,
//! conditional requires, all stored calls and original local observer symbols.
//! No cloned Program, fabricated VerifiedProgram, object, machine or host.
use super::{
    copy_abi::CopyShape,
    word_width::{MathValue, WordKind},
};
use rable_logic::file_fold::{
    FileFoldBounds, FileFoldReportScratch, FileFoldRootIndices, FileFoldScratch,
    PrivateFileFoldAbi, PrivateFileFoldReportAbi, VerifiedFileFold, VerifiedFileFoldReport,
};
use rable_mir::{BinOp, Expr, ExprKind, Function, Program, Statement, Terminator, Ty, UnOp};
use std::collections::{BTreeMap, BTreeSet};
type R<T> = Result<T, String>;
fn err(s: &str) -> String {
    format!("private fold callback source plan: {s}")
}
fn kind(t: &Ty) -> R<WordKind> {
    WordKind::from_ty(t).map_err(|why| format!("{why:?}"))
}
#[derive(Clone, Copy, Debug)]
pub(super) enum Source<'p> {
    Fold(&'p VerifiedFileFold),
    Report(&'p VerifiedFileFoldReport),
}
#[derive(Debug)]
enum Authority<'p> {
    Fold(PrivateFileFoldAbi<'p>),
    Report(PrivateFileFoldReportAbi<'p>),
}
impl<'p> Authority<'p> {
    fn fold(&self) -> &PrivateFileFoldAbi<'p> {
        match self {
            Self::Fold(p) => p,
            Self::Report(p) => p.fold(),
        }
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(super) enum Namespace {
    Fold,
    Formatter,
}
impl Namespace {
    fn symbol(self, id: usize) -> String {
        format!(
            "{}{}",
            match self {
                Self::Fold => "rable_fn_",
                Self::Formatter => "rable_format_fn_",
            },
            id
        )
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(super) struct Identity {
    pub(super) namespace: Namespace,
    pub(super) source: usize,
    pub(super) observer: usize,
}
impl Identity {
    pub(super) fn symbol(self) -> String {
        self.namespace.symbol(self.observer)
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum RootRole {
    Init,
    Step,
    Finish,
    Formatter,
}
#[derive(Clone, Copy)]
enum View<'a, 'p> {
    Fold(&'a PrivateFileFoldAbi<'p>),
    Formatter(&'a PrivateFileFoldReportAbi<'p>),
}
impl<'p> View<'_, 'p> {
    fn program(self) -> &'p Program {
        match self {
            Self::Fold(p) => p.program(),
            Self::Formatter(p) => p.formatter_program(),
        }
    }
    fn namespace(self) -> Namespace {
        match self {
            Self::Fold(_) => Namespace::Fold,
            Self::Formatter(_) => Namespace::Formatter,
        }
    }
    fn reachable(self, n: &str) -> bool {
        match self {
            Self::Fold(p) => p.reachable_function(n),
            Self::Formatter(p) => p.reachable_formatter_function(n),
        }
    }
    fn checked(self, n: &str, id: u32) -> bool {
        match self {
            Self::Fold(p) => p.check_proved(n, id),
            Self::Formatter(p) => p.formatter_check_proved(n, id),
        }
    }
    fn dead(self, n: &str, b: usize) -> bool {
        match self {
            Self::Fold(p) => p.block_unreachable(n, b),
            Self::Formatter(p) => p.formatter_block_unreachable(n, b),
        }
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum WirePosition {
    Register(usize),
    Stack {
        outgoing_bytes: usize,
        incoming_rbp_bytes: usize,
    },
}
fn wire(i: usize) -> R<WirePosition> {
    if i >= 32 {
        return Err(err("flattened ordinary ABI exceeds 32 words"));
    }
    Ok(if i < 6 {
        WirePosition::Register(i)
    } else {
        WirePosition::Stack {
            outgoing_bytes: (i - 6) * 8,
            incoming_rbp_bytes: 16 + (i - 6) * 8,
        }
    })
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Lane {
    pub(super) formal: usize,
    pub(super) local: usize,
    pub(super) lane: usize,
    pub(super) source_word: usize,
    pub(super) ordinal: usize,
    pub(super) kind: WordKind,
    pub(super) position: WirePosition,
}
#[derive(Debug)]
pub(super) struct Formal<'p> {
    pub(super) position: usize,
    pub(super) local: usize,
    pub(super) shape: CopyShape<'p>,
    pub(super) source_start: usize,
    pub(super) lanes: Vec<Lane>,
}
#[derive(Debug)]
pub(super) enum Return<'p> {
    Scalar(WordKind),
    Hidden {
        shape: CopyShape<'p>,
        ordinal: usize,
        position: WirePosition,
        sentinel: u64,
    },
}
impl Return<'_> {
    fn hidden(&self) -> bool {
        matches!(self, Self::Hidden { .. })
    }
    pub(super) fn words(&self) -> usize {
        match self {
            Self::Scalar(_) => 1,
            Self::Hidden { shape, .. } => shape.word_count(),
        }
    }
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum Predicate {
    Lane {
        formal: usize,
        field_path: Vec<usize>,
        source_word: usize,
        kind: WordKind,
    },
    Constant {
        kind: WordKind,
        bits: u64,
    },
    Compare {
        op: BinOp,
        kind: WordKind,
        lhs: Box<Self>,
        rhs: Box<Self>,
    },
    And(Box<Self>, Box<Self>),
    Or(Box<Self>, Box<Self>),
    Not(Box<Self>),
}
impl Predicate {
    fn kind(&self) -> WordKind {
        match self {
            Self::Lane { kind, .. } | Self::Constant { kind, .. } => *kind,
            _ => WordKind::Bool,
        }
    }
    fn value<'p>(
        expr: &'p Expr,
        formals: &[Formal<'p>],
    ) -> R<(usize, Vec<usize>, usize, CopyShape<'p>)> {
        match &expr.kind {
            ExprKind::Local(id) => {
                let f = formals
                    .iter()
                    .find(|f| f.local == *id)
                    .ok_or_else(|| err("contract expression not an original formal"))?;
                if f.shape.ty() != &expr.ty {
                    return Err(err("contract formal exact type differs"));
                }
                Ok((f.position, vec![], f.source_start, f.shape.clone()))
            }
            ExprKind::Field(base, index) => {
                let (formal, mut path, start, shape) = Self::value(base, formals)?;
                let field = shape.field(*index)?;
                if field.shape.ty() != &expr.ty {
                    return Err(err("contract field nominal type differs"));
                }
                path.push(*index);
                Ok((
                    formal,
                    path,
                    start
                        .checked_add(field.offset)
                        .ok_or_else(|| err("contract field offset overflow"))?,
                    field.shape,
                ))
            }
            _ => Err(err(
                "contract operand outside original scalar/record formal projection",
            )),
        }
    }
    fn prepare<'p>(e: &'p Expr, formals: &[Formal<'p>], depth: usize) -> R<Self> {
        if depth > 64 {
            return Err(err("conditional fold contract depth"));
        }
        let k = kind(&e.ty)?;
        let result = match &e.kind {
            ExprKind::Local(_) | ExprKind::Field(..) => {
                let (formal, field_path, source_word, shape) = Self::value(e, formals)?;
                if shape.lanes() != [k] {
                    return Err(err("contract projection is not exact scalar lane"));
                }
                Self::Lane {
                    formal,
                    field_path,
                    source_word,
                    kind: k,
                }
            }
            ExprKind::Int(n) => Self::Constant {
                kind: k,
                bits: k
                    .encode(MathValue::Integer(*n))
                    .map_err(|why| format!("{why:?}"))?,
            },
            ExprKind::Bool(b) => Self::Constant {
                kind: k,
                bits: k
                    .encode(MathValue::Bool(*b))
                    .map_err(|why| format!("{why:?}"))?,
            },
            ExprKind::Binary(op, l, r)
                if matches!(
                    op,
                    BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
                ) =>
            {
                let lhs = Box::new(Self::prepare(l, formals, depth + 1)?);
                let rhs = Box::new(Self::prepare(r, formals, depth + 1)?);
                if lhs.kind() != rhs.kind()
                    || k != WordKind::Bool
                    || (lhs.kind() == WordKind::Bool && !matches!(op, BinOp::Eq | BinOp::Ne))
                {
                    return Err(err("contract typed comparison differs"));
                }
                Self::Compare {
                    op: *op,
                    kind: lhs.kind(),
                    lhs,
                    rhs,
                }
            }
            ExprKind::Binary(op, l, r) if matches!(op, BinOp::And | BinOp::Or) => {
                let lhs = Box::new(Self::prepare(l, formals, depth + 1)?);
                let rhs = Box::new(Self::prepare(r, formals, depth + 1)?);
                if lhs.kind() != WordKind::Bool
                    || rhs.kind() != WordKind::Bool
                    || k != WordKind::Bool
                {
                    return Err(err("contract Bool operators differ"));
                }
                if *op == BinOp::And {
                    Self::And(lhs, rhs)
                } else {
                    Self::Or(lhs, rhs)
                }
            }
            ExprKind::Unary(UnOp::Not, x) => {
                let p = Box::new(Self::prepare(x, formals, depth + 1)?);
                if p.kind() != WordKind::Bool || k != WordKind::Bool {
                    return Err(err("contract logical not type differs"));
                }
                Self::Not(p)
            }
            _ => {
                return Err(err(
                    "contract outside first finite total projection predicate subset",
                ));
            }
        };
        if result.kind() != k {
            return Err(err("contract result kind differs"));
        }
        Ok(result)
    }
    #[cfg(test)]
    fn evaluate(&self, words: &[u64]) -> R<u64> {
        Ok(match self {
            Self::Lane {
                source_word, kind, ..
            } => {
                let v = *words
                    .get(*source_word)
                    .ok_or_else(|| err("contract original lane absent"))?;
                if !kind.canonical(v) {
                    return Err(err("contract original lane noncanonical"));
                }
                v
            }
            Self::Constant { bits, .. } => *bits,
            Self::Compare { op, kind, lhs, rhs } => kind
                .compare(*op, lhs.evaluate(words)?, rhs.evaluate(words)?)
                .map_err(|why| format!("{why:?}"))?,
            Self::And(a, b) => u64::from(a.evaluate(words)? == 1 && b.evaluate(words)? == 1),
            Self::Or(a, b) => u64::from(a.evaluate(words)? == 1 || b.evaluate(words)? == 1),
            Self::Not(a) => u64::from(a.evaluate(words)? == 0),
        })
    }
}
#[derive(Debug)]
pub(super) struct Contract<'p> {
    pub(super) source: &'p Expr,
    pub(super) predicate: Option<Predicate>,
}
#[derive(Debug)]
pub(super) struct LoopCut<'p> {
    pub(super) block: usize,
    pub(super) invariants: &'p [Expr],
    pub(super) decreases: &'p Expr,
}
#[derive(Debug)]
pub(super) struct Frame<'p> {
    pub(super) identity: Identity,
    pub(super) source: &'p Function,
    pub(super) locals: Vec<CopyShape<'p>>,
    pub(super) formals: Vec<Formal<'p>>,
    pub(super) result: Return<'p>,
    pub(super) wire_words: usize,
    pub(super) contracts: Vec<Contract<'p>>,
    pub(super) loop_cuts: Vec<LoopCut<'p>>,
}
#[cfg(test)]
impl Frame<'_> {
    /// Conditional domain only over all complete canonical source value
    /// lanes. Hidden result pointer is not a source argument or proposition.
    pub(super) fn domain(&self, words: &[u64]) -> R<bool> {
        if words.len() + usize::from(self.result.hidden()) != self.wire_words {
            return Err(err("conditional original source lane extent differs"));
        }
        for f in &self.formals {
            for l in &f.lanes {
                if !l.kind.canonical(words[l.source_word]) {
                    return Err(err("conditional original source lane noncanonical"));
                }
            }
        }
        for c in &self.contracts {
            let p = c
                .predicate
                .as_ref()
                .ok_or_else(|| err("unsupported exact original requires"))?;
            if p.evaluate(words)? != 1 {
                return Ok(false);
            }
        }
        Ok(true)
    }
}
#[derive(Debug)]
pub(super) struct Call<'p> {
    pub(super) caller: Identity,
    pub(super) block: usize,
    pub(super) statement: usize,
    pub(super) callee: Identity,
    pub(super) destination: usize,
    pub(super) arguments: &'p [Expr],
    pub(super) requires: &'p [Expr],
    pub(super) live: bool,
    pub(super) wire_words: usize,
    pub(super) hidden_result: bool,
}
#[derive(Clone, Debug, Eq, PartialEq)]
#[cfg(test)]
pub(super) enum Pending {
    RequiresGuard(Identity),
    UnsupportedContract(Identity, usize),
    AggregateCall(Identity, usize, usize),
    StackArguments(Identity),
    RankedLoop(Identity, usize),
}
#[derive(Debug)]
pub(super) struct Graph<'p> {
    pub(super) program: &'p Program,
    pub(super) roots: Vec<(RootRole, Identity)>,
    pub(super) frames: BTreeMap<usize, Frame<'p>>,
    pub(super) calls: Vec<Call<'p>>,
    #[cfg(test)]
    pub(super) pending: Vec<Pending>,
}
fn frame<'p>(view: View<'_, 'p>, id: Identity) -> R<Frame<'p>> {
    let source = &view.program().functions[id.source];
    if !source.total
        || !source.verified
        || !view.reachable(&source.name)
        || source.entry >= source.blocks.len()
        || source.blocks.len() > 256
        || source.locals.len() > 256
        || source
            .blocks
            .iter()
            .map(|b| b.statements.len())
            .sum::<usize>()
            > 4096
    {
        return Err(err("exact original scoped fold function shape differs"));
    }
    let locals = source
        .locals
        .iter()
        .map(|l| CopyShape::new(&l.ty))
        .collect::<R<Vec<_>>>()?;
    if locals.iter().map(CopyShape::word_count).sum::<usize>() > 256 {
        return Err(err("complete Copy local frame extent"));
    }
    let result = if let Ok(k) = kind(&source.ret) {
        Return::Scalar(k)
    } else {
        Return::Hidden {
            shape: CopyShape::new(&source.ret)?,
            ordinal: 0,
            position: wire(0)?,
            sentinel: 0,
        }
    };
    let hidden = usize::from(result.hidden());
    let mut source_word = 0;
    let mut formals = vec![];
    let mut seen = BTreeSet::new();
    for (position, &local) in source.params.iter().enumerate() {
        if !seen.insert(local) || source.locals.get(local).is_none_or(|l| l.mutable) {
            return Err(err("original immutable formal absent/alias"));
        }
        let shape = locals[local].clone();
        let start = source_word;
        let mut lanes = vec![];
        for (lane, &k) in shape.lanes().iter().enumerate() {
            let ordinal = hidden + source_word;
            lanes.push(Lane {
                formal: position,
                local,
                lane,
                source_word,
                ordinal,
                kind: k,
                position: wire(ordinal)?,
            });
            source_word += 1;
        }
        formals.push(Formal {
            position,
            local,
            shape,
            source_start: start,
            lanes,
        });
    }
    let wire_words = hidden + source_word;
    if wire_words > 32 {
        return Err(err("exact conditional root wire extent"));
    }
    let mut contracts = vec![];
    for e in &source.requires {
        if e.ty != Ty::Bool {
            return Err(err("original conditional requires type"));
        }
        contracts.push(Contract {
            source: e,
            predicate: Predicate::prepare(e, &formals, 0).ok(),
        });
    }
    let loop_cuts = source
        .blocks
        .iter()
        .enumerate()
        .filter_map(|(block, b)| {
            b.decreases.as_ref().map(|decreases| LoopCut {
                block,
                invariants: &b.invariants,
                decreases,
            })
        })
        .collect();
    Ok(Frame {
        identity: id,
        source,
        locals,
        formals,
        result,
        wire_words,
        contracts,
        loop_cuts,
    })
}
fn graph<'p>(view: View<'_, 'p>, roots: &[(RootRole, usize)]) -> R<Graph<'p>> {
    let program = view.program();
    let names = program
        .functions
        .iter()
        .enumerate()
        .map(|(i, f)| (f.name.as_str(), i))
        .collect::<BTreeMap<_, _>>();
    if names.len() != program.functions.len() || program.functions.len() > 64 {
        return Err(err("original graph declaration bound/identity"));
    }
    let root_ids = roots.iter().map(|&(_, i)| i).collect::<BTreeSet<_>>();
    if root_ids.len() != roots.len() || root_ids.iter().any(|&i| i >= program.functions.len()) {
        return Err(err("original root ID differs"));
    }
    // Exact OLD observer local symbol numbers: roots first in ABI order,
    // then all stored declarations in original order (unreachable positions
    // still consume their numbering; they do not get machine definitions).
    let order = roots
        .iter()
        .map(|&(_, i)| i)
        .chain((0..program.functions.len()).filter(|i| !root_ids.contains(i)))
        .collect::<Vec<_>>();
    let identities = order
        .iter()
        .enumerate()
        .map(|(observer, &source)| {
            (
                source,
                Identity {
                    namespace: view.namespace(),
                    source,
                    observer,
                },
            )
        })
        .collect::<BTreeMap<_, _>>();
    let mut reachable = BTreeSet::new();
    let mut pending = roots.iter().map(|&(_, i)| i).collect::<Vec<_>>();
    while let Some(id) = pending.pop() {
        if !reachable.insert(id) {
            continue;
        }
        let f = &program.functions[id];
        for s in f.blocks.iter().flat_map(|b| &b.statements) {
            if let Statement::Call { function, .. } = s {
                pending.push(
                    *names
                        .get(function.as_str())
                        .ok_or_else(|| err("stored original callee absent"))?,
                );
            }
        }
    }
    if program
        .functions
        .iter()
        .enumerate()
        .any(|(i, f)| reachable.contains(&i) != view.reachable(&f.name))
    {
        return Err(err(
            "exact stored reachable closure differs from private proof",
        ));
    }
    let frames = reachable
        .iter()
        .map(|&id| Ok((id, frame(view, identities[&id])?)))
        .collect::<R<BTreeMap<_, _>>>()?;
    let mut calls = vec![];
    #[cfg(test)]
    let mut pending = vec![];
    for (&id, f) in &frames {
        #[cfg(test)]
        if f.wire_words > 6 {
            pending.push(Pending::StackArguments(f.identity));
        }
        #[cfg(test)]
        if f.source
            .requires
            .iter()
            .any(|e| e.kind != ExprKind::Bool(true))
        {
            pending.push(Pending::RequiresGuard(f.identity));
        }
        #[cfg(test)]
        for (i, c) in f.contracts.iter().enumerate() {
            if c.predicate.is_none() {
                pending.push(Pending::UnsupportedContract(f.identity, i));
            }
        }
        #[cfg(test)]
        for c in &f.loop_cuts {
            pending.push(Pending::RankedLoop(f.identity, c.block));
        }
        for (block, b) in f.source.blocks.iter().enumerate() {
            let live = !view.dead(&f.source.name, block);
            let edges = match &b.terminator {
                Terminator::Goto(to) => vec![*to],
                Terminator::Branch {
                    then_block,
                    else_block,
                    ..
                } => vec![*then_block, *else_block],
                _ => vec![],
            };
            if edges.iter().any(|&to| to >= f.source.blocks.len()) {
                return Err(err("original scoped CFG target differs"));
            }
            for (statement, s) in b.statements.iter().enumerate() {
                match s {
                    Statement::Call {
                        dest,
                        function,
                        args,
                    } => {
                        let callee = *names
                            .get(function.as_str())
                            .ok_or_else(|| err("original call target absent"))?;
                        let g = frames
                            .get(&callee)
                            .ok_or_else(|| err("original call scope escaped"))?;
                        if args.len() != g.formals.len()
                            || f.locals.get(*dest).is_none_or(|l| l.ty() != &g.source.ret)
                            || args
                                .iter()
                                .zip(&g.formals)
                                .any(|(a, p)| &a.ty != p.shape.ty())
                        {
                            return Err(err(
                                "original exact aggregate call arguments/result shape differs",
                            ));
                        }
                        #[cfg(test)]
                        if g.result.hidden()
                            || g.formals.iter().any(|p| kind(p.shape.ty()).is_err())
                        {
                            pending.push(Pending::AggregateCall(f.identity, block, statement));
                        }
                        calls.push(Call {
                            caller: identities[&id],
                            block,
                            statement,
                            callee: g.identity,
                            destination: *dest,
                            arguments: args,
                            requires: &g.source.requires,
                            live,
                            wire_words: g.wire_words,
                            hidden_result: g.result.hidden(),
                        });
                    }
                    Statement::Check { id, .. } if live && !view.checked(&f.source.name, *id) => {
                        return Err(err("original scoped live check not proved"));
                    }
                    _ => {}
                }
            }
        }
    }
    fn visit(
        id: usize,
        calls: &[Call<'_>],
        active: &mut BTreeSet<usize>,
        done: &mut BTreeSet<usize>,
    ) -> R<()> {
        if done.contains(&id) {
            return Ok(());
        }
        if !active.insert(id) || active.len() > 16 {
            return Err(err(
                "recursive original scoped closure outside first lowering",
            ));
        }
        for c in calls.iter().filter(|c| c.caller.source == id) {
            visit(c.callee.source, calls, active, done)?;
        }
        active.remove(&id);
        done.insert(id);
        Ok(())
    }
    let mut done = BTreeSet::new();
    for id in root_ids {
        visit(id, &calls, &mut BTreeSet::new(), &mut done)?;
    }
    Ok(Graph {
        program,
        roots: roots
            .iter()
            .map(|&(role, id)| (role, identities[&id]))
            .collect(),
        frames,
        calls,
        #[cfg(test)]
        pending,
    })
}
#[derive(Debug)]
pub(super) struct Plan<'p> {
    pub(super) source: Source<'p>,
    authority: Authority<'p>,
    pub(super) fold: Graph<'p>,
    pub(super) formatter: Option<Graph<'p>>,
    pub(super) scratch: FileFoldScratch,
    pub(super) report_scratch: Option<FileFoldReportScratch>,
    pub(super) bounds: FileFoldBounds,
}
impl<'p> Plan<'p> {
    pub(super) fn fold_abi(&self) -> &PrivateFileFoldAbi<'p> {
        self.authority.fold()
    }
    pub(super) fn report_abi(&self) -> Option<&PrivateFileFoldReportAbi<'p>> {
        match &self.authority {
            Authority::Fold(_) => None,
            Authority::Report(p) => Some(p),
        }
    }
}
pub(super) fn prepare(source: Source<'_>) -> R<Plan<'_>> {
    let authority = match source {
        Source::Fold(p) => Authority::Fold(p.private_abi()?),
        Source::Report(p) => Authority::Report(p.private_abi()?),
    };
    let abi = authority.fold();
    let FileFoldRootIndices { init, step, finish } = abi.roots();
    let entries = abi.entries();
    let scratch = abi.scratch();
    let bounds = abi.bounds();
    let fold = graph(
        View::Fold(abi),
        &[
            (RootRole::Init, init),
            (RootRole::Step, step),
            (RootRole::Finish, finish),
        ],
    )?;
    if !std::ptr::eq(fold.frames[&init].source, entries.init)
        || !std::ptr::eq(fold.frames[&step].source, entries.step)
        || !std::ptr::eq(fold.frames[&finish].source, entries.finish)
        || [
            fold.frames[&init].wire_words,
            fold.frames[&step].wire_words,
            fold.frames[&finish].wire_words,
        ] != [
            abi.init_argument_words(),
            abi.step_argument_words(),
            abi.finish_argument_words(),
        ]
        || fold.frames[&init].result.words() != abi.state_result_words()
        || fold.frames[&step].result.words() != abi.state_result_words()
        || fold.frames[&finish].result.hidden()
        || fold.frames[&finish].result.words() != abi.finish_result_words()
    {
        return Err(err("exact original fold root signatures differ"));
    }
    let (formatter, report_scratch) = if let Authority::Report(report) = &authority {
        let id = report.formatter_index();
        let g = graph(View::Formatter(report), &[(RootRole::Formatter, id)])?;
        let f = &g.frames[&id];
        if !std::ptr::eq(f.source, report.formatter())
            || f.wire_words != report.formatter_argument_words()
            || !f.result.hidden()
            || f.result.words() != report.formatter_result_words()
            || report.max_report_bytes() != 16
            || report.max_write_calls() != 16
            || report.write_failure_status() != 136
            || !g.frames.contains_key(&report.original_formatter_index())
        {
            return Err(err("exact original separate report formatter ABI differs"));
        }
        (Some(g), Some(report.scratch()))
    } else {
        (None, None)
    };
    Ok(Plan {
        source,
        authority,
        fold,
        formatter,
        scratch,
        report_scratch,
        bounds,
    })
}
#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::file_fold::{verify_fixed_file_fold, verify_fixed_file_fold_report};
    use rable_mir::pure_file_fold::{lower_report_standalone, lower_standalone};
    const SOURCE: &str = include_str!("../../../../examples/bounded-file-fold/main.rb");
    const FORMATTER: &str = r#"struct Report{lo:u64,hi:u64,used:u64}
#[verified] #[total] fn report_digit(check:u64)->u64 ensures{result<=9}{return check%10;}
#[verified] #[total] fn fold_report(s:State)->Report {let lo:u64=2322221545502373235;let hi:u64=729628681037160496+report_digit(s.check);if s.count==0{return new Report{lo:lo,hi:hi,used:0};}if s.count>256{return new Report{lo:lo,hi:hi,used:9};}return new Report{lo:lo,hi:hi,used:16};}"#;
    #[test]
    fn original_multi_root_conditional_fold_and_exact_observer_symbols() {
        let pure = lower_standalone(&rable_syntax::parse(SOURCE).unwrap()).unwrap();
        let p = verify_fixed_file_fold(&pure, 4096).unwrap();
        let plan = prepare(Source::Fold(&p)).unwrap();
        assert!(matches!(plan.source,Source::Fold(q) if std::ptr::eq(q,&p)));
        let abi = plan.fold_abi();
        assert!(std::ptr::eq(plan.fold.program, abi.program()));
        assert_eq!(plan.scratch, abi.scratch());
        assert_eq!(plan.bounds, abi.bounds());
        assert!(plan.formatter.is_none() && plan.report_abi().is_none());
        assert_eq!(
            plan.fold
                .roots
                .iter()
                .map(|(_, i)| i.symbol())
                .collect::<Vec<_>>(),
            ["rable_fn_0", "rable_fn_1", "rable_fn_2"]
        );
        let roots = abi.roots();
        let step = &plan.fold.frames[&roots.step];
        assert_eq!(step.result.words(), 2);
        assert_eq!(step.wire_words, 6);
        assert!(step.result.hidden());
        assert_eq!(
            step.formals[0]
                .lanes
                .iter()
                .map(|l| l.ordinal)
                .collect::<Vec<_>>(),
            [1, 2]
        );
        assert_eq!(step.formals[1].lanes[0].ordinal, 3);
        assert_eq!(step.formals[3].lanes[0].ordinal, 5);
        assert!(step.domain(&[4096, 127, 0, 0, 16]).unwrap());
        assert!(!step.domain(&[4097, 127, 0, 0, 16]).unwrap());
        assert!(!step.domain(&[0, 128, 0, 0, 16]).unwrap());
        assert!(!step.domain(&[0, 0, 0, 0, 0]).unwrap());
        assert!(!step.domain(&[0, 0, 0, 0, 17]).unwrap());
        let finish = &plan.fold.frames[&roots.finish];
        assert!(finish.domain(&[0, 127]).unwrap());
        assert!(!finish.domain(&[0, 128]).unwrap());
        assert!(
            plan.fold
                .pending
                .iter()
                .any(|b| matches!(b, Pending::RankedLoop(..)))
        );
        assert!(
            plan.fold
                .pending
                .iter()
                .any(|b| matches!(b, Pending::AggregateCall(..)))
        );
        assert!(
            !plan
                .fold
                .pending
                .iter()
                .any(|b| matches!(b, Pending::UnsupportedContract(..)))
        );
        for c in &plan.fold.calls {
            let f = &plan.fold.frames[&c.caller.source];
            let g = &plan.fold.frames[&c.callee.source];
            let Statement::Call { dest, args, .. } =
                &f.source.blocks[c.block].statements[c.statement]
            else {
                panic!()
            };
            assert_eq!(*dest, c.destination);
            assert_eq!(args, c.arguments);
            assert_eq!(c.requires, g.source.requires);
            assert_eq!(c.hidden_result, g.result.hidden());
            assert_eq!(c.wire_words, g.wire_words);
            assert_eq!(c.live, !abi.block_unreachable(&f.source.name, c.block));
        }
    }
    #[test]
    fn original_separate_report_formatter_namespace_and_state_domain() {
        let source = format!("{SOURCE}\n{FORMATTER}");
        let pure = lower_report_standalone(&rable_syntax::parse(&source).unwrap()).unwrap();
        let p = verify_fixed_file_fold_report(&pure, 4096).unwrap();
        let plan = prepare(Source::Report(&p)).unwrap();
        let abi = plan.report_abi().unwrap();
        let g = plan.formatter.as_ref().unwrap();
        assert!(std::ptr::eq(g.program, abi.formatter_program()));
        assert_eq!(plan.report_scratch, Some(abi.scratch()));
        assert_eq!(g.roots[0].1.symbol(), "rable_format_fn_0");
        let f = &g.frames[&abi.formatter_index()];
        assert_eq!(f.wire_words, 3);
        assert_eq!(f.result.words(), 3);
        assert!(f.result.hidden());
        assert!(f.domain(&[4096, 127]).unwrap());
        assert!(!f.domain(&[0, 128]).unwrap());
        assert!(
            g.frames
                .values()
                .all(|f| f.identity.namespace == Namespace::Formatter)
        );
        assert!(
            plan.fold
                .frames
                .values()
                .all(|f| f.identity.namespace == Namespace::Fold)
        );
        assert!(
            g.calls
                .iter()
                .any(|c| c.callee.source == abi.original_formatter_index())
        );
        assert!(
            !g.pending
                .iter()
                .any(|b| matches!(b, Pending::UnsupportedContract(..)))
        );
    }
}
