//! Exact conditional source/ABI catalogue for the private repeated stream
//! callback closure, without ordinary proof admission or a machine companion.
//! Retains every stored CFG edge, proof-bound check, root, call and nominal
//! Copy lane. Unsupported guards and lowering requirements remain explicit.
use super::{
    copy_abi::CopyShape,
    stream_report_abi::{self as stream, Arg, Role, Transport},
    word_width::{MathValue, WordKind},
};
use rable_logic::VerifiedStreamTransition;
use rable_mir::{BinOp, Expr, ExprKind, Function, Statement, Terminator, Ty, UnOp};
use std::collections::{BTreeMap, BTreeSet};

type R<T> = Result<T, String>;
fn err(reason: &str) -> String {
    format!("private repeated stream callback plan: {reason}")
}
fn kind(ty: &Ty) -> R<WordKind> {
    WordKind::from_ty(ty).map_err(|why| format!("{why:?}"))
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(super) struct Identity {
    pub(super) source: usize,
    pub(super) observer: usize,
}
impl Identity {
    pub(super) fn symbol(self) -> String {
        format!("rable_fn_{}", self.observer)
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Wire {
    Reg(usize),
    Stack {
        caller_rsp: usize,
        callee_rbp: usize,
    },
}
fn wire(ordinal: usize) -> R<Wire> {
    if ordinal >= 32 {
        return Err(err("ordinary Copy wire budget"));
    }
    Ok(if ordinal < 6 {
        Wire::Reg(ordinal)
    } else {
        Wire::Stack {
            caller_rsp: (ordinal - 6) * 8,
            callee_rbp: 16 + (ordinal - 6) * 8,
        }
    })
}
#[derive(Clone, Debug)]
pub(super) struct Formal<'p> {
    pub(super) local: usize,
    pub(super) shape: CopyShape<'p>,
    pub(super) first: usize,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Lane {
    pub(super) formal: usize,
    pub(super) local: usize,
    pub(super) projection: usize,
    pub(super) source_word: usize,
    pub(super) kind: WordKind,
    pub(super) ordinal: usize,
    pub(super) wire: Wire,
}
#[derive(Debug)]
pub(super) enum ResultAbi<'p> {
    Scalar(WordKind),
    Hidden {
        shape: CopyShape<'p>,
        wire: Wire,
        sentinel: u64,
    },
}
impl ResultAbi<'_> {
    pub(super) fn hidden(&self) -> bool {
        matches!(self, Self::Hidden { .. })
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
    fn projection<'p>(
        expr: &Expr,
        formals: &[Formal<'p>],
        depth: usize,
    ) -> R<(usize, Vec<usize>, usize, CopyShape<'p>)> {
        if depth > 64 {
            return Err(err("guard projection depth"));
        }
        let (formal, path, offset, shape) = match &expr.kind {
            ExprKind::Local(id) => {
                let (formal, f) = formals
                    .iter()
                    .enumerate()
                    .find(|(_, f)| f.local == *id)
                    .ok_or_else(|| err("requires operand not an original formal"))?;
                (formal, vec![], f.first, f.shape.clone())
            }
            ExprKind::Field(base, index) => {
                let (formal, mut path, first, shape) = Self::projection(base, formals, depth + 1)?;
                path.push(*index);
                let field = shape.field(*index)?;
                (
                    formal,
                    path,
                    first
                        .checked_add(field.offset)
                        .ok_or_else(|| err("guard field extent"))?,
                    field.shape,
                )
            }
            _ => return Err(err("guard operand outside exact formal projection")),
        };
        if shape.ty() != &expr.ty {
            return Err(err("guard projection nominal type differs"));
        }
        Ok((formal, path, offset, shape))
    }
    fn check(expr: &Expr, formals: &[Formal<'_>], depth: usize) -> R<Self> {
        if depth > 64 {
            return Err(err("guard expression depth"));
        }
        let k = kind(&expr.ty)?;
        let result = match &expr.kind {
            ExprKind::Local(_) | ExprKind::Field(..) => {
                let (formal, field_path, source_word, shape) = Self::projection(expr, formals, 0)?;
                if shape.lanes() != [k] {
                    return Err(err("guard projection is not scalar"));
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
            ExprKind::Binary(op, a, b) => {
                let lhs = Box::new(Self::check(a, formals, depth + 1)?);
                let rhs = Box::new(Self::check(b, formals, depth + 1)?);
                if lhs.kind() != rhs.kind() || k != WordKind::Bool {
                    return Err(err("guard binary types differ"));
                }
                match op {
                    BinOp::And | BinOp::Or if lhs.kind() == WordKind::Bool => {
                        if *op == BinOp::And {
                            Self::And(lhs, rhs)
                        } else {
                            Self::Or(lhs, rhs)
                        }
                    }
                    BinOp::Eq | BinOp::Ne => Self::Compare {
                        op: *op,
                        kind: lhs.kind(),
                        lhs,
                        rhs,
                    },
                    BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
                        if lhs.kind() != WordKind::Bool =>
                    {
                        Self::Compare {
                            op: *op,
                            kind: lhs.kind(),
                            lhs,
                            rhs,
                        }
                    }
                    _ => return Err(err("unsupported exact requires binary operation")),
                }
            }
            ExprKind::Unary(UnOp::Not, a) => {
                let a = Self::check(a, formals, depth + 1)?;
                if a.kind() != WordKind::Bool || k != WordKind::Bool {
                    return Err(err("requires Not must be Bool"));
                }
                Self::Not(Box::new(a))
            }
            _ => return Err(err("requires guard outside first total predicate subset")),
        };
        if result.kind() != k {
            return Err(err("requires exact result kind differs"));
        }
        Ok(result)
    }
    #[cfg(test)]
    fn eval(&self, words: &[u64]) -> R<u64> {
        Ok(match self {
            Self::Lane {
                source_word, kind, ..
            } => {
                let w = *words
                    .get(*source_word)
                    .ok_or_else(|| err("requires lane absent"))?;
                if !kind.canonical(w) {
                    return Err(err("requires lane noncanonical"));
                }
                w
            }
            Self::Constant { bits, .. } => *bits,
            Self::Compare { op, kind, lhs, rhs } => kind
                .compare(*op, lhs.eval(words)?, rhs.eval(words)?)
                .map_err(|why| format!("{why:?}"))?,
            Self::And(a, b) => u64::from(a.eval(words)? == 1 && b.eval(words)? == 1),
            Self::Or(a, b) => u64::from(a.eval(words)? == 1 || b.eval(words)? == 1),
            Self::Not(a) => u64::from(a.eval(words)? == 0),
        })
    }
}
#[derive(Debug)]
pub(super) struct Guard<'p> {
    pub(super) source: &'p Expr,
    pub(super) predicate: Option<Predicate>,
}
#[derive(Debug)]
pub(super) struct Block<'p> {
    pub(super) id: usize,
    pub(super) source: &'p rable_mir::BasicBlock,
    pub(super) live: bool,
    pub(super) successors: Vec<usize>,
    pub(super) checks: Vec<(usize, bool)>,
}
#[derive(Debug)]
pub(super) struct Frame<'p> {
    pub(super) identity: Identity,
    pub(super) source: &'p Function,
    pub(super) locals: Vec<CopyShape<'p>>,
    pub(super) formals: Vec<Formal<'p>>,
    pub(super) lanes: Vec<Lane>,
    pub(super) result: ResultAbi<'p>,
    pub(super) wire_words: usize,
    pub(super) guards: Vec<Guard<'p>>,
    pub(super) blocks: Vec<Block<'p>>,
}
#[cfg(test)]
impl Frame<'_> {
    /// Evaluate only the exact original finite requires domain. This is not
    /// proof of call-site discharge, and hidden result pointer is not a
    /// source value. An unsupported clause makes the whole guard unavailable.
    pub(super) fn domain(&self, words: &[u64]) -> R<bool> {
        if words.len() != self.lanes.len()
            || !self
                .lanes
                .iter()
                .zip(words)
                .all(|(l, w)| l.kind.canonical(*w))
        {
            return Err(err("guard source lanes malformed"));
        }
        if self.guards.iter().any(|g| g.predicate.is_none()) {
            return Err(err("complete original requires guard unavailable"));
        }
        for g in &self.guards {
            let p = g
                .predicate
                .as_ref()
                .ok_or_else(|| err("requires guard unavailable"))?;
            if p.eval(words)? != 1 {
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
    pub(super) source: &'p Statement,
    pub(super) callee: Identity,
    pub(super) destination: usize,
    pub(super) arguments: &'p [Expr],
    pub(super) requires: &'p [Expr],
    pub(super) live: bool,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum Pending {
    RequiresGuard(Identity),
    UnsupportedRequires(Identity, usize),
    RankedLoop(Identity, usize),
    AggregateCall(Identity, usize, usize),
    StackIngress(Identity),
    CheckedCompanion,
}
#[derive(Debug)]
pub(super) struct Plan<'p> {
    pub(super) caller: stream::Plan<'p>,
    pub(super) roots: [Identity; 2],
    pub(super) frames: BTreeMap<usize, Frame<'p>>,
    pub(super) calls: Vec<Call<'p>>,
    pub(super) pending: Vec<Pending>,
}
#[cfg(test)]
impl Plan<'_> {
    pub(super) fn require_own_companion(&self) -> R<()> {
        self.caller.require_own_companion()
    }
}
fn frame<'p>(caller: &stream::Plan<'p>, identity: Identity) -> R<Frame<'p>> {
    let source = &caller.abi.program().functions[identity.source];
    if !source.total
        || !source.verified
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
        return Err(err("original scoped body shape exceeds budget"));
    }
    let locals = source
        .locals
        .iter()
        .map(|l| CopyShape::new(&l.ty))
        .collect::<R<Vec<_>>>()?;
    if locals.iter().map(CopyShape::word_count).sum::<usize>() > 256 {
        return Err(err("complete local lane budget"));
    }
    let result = if let Ok(k) = kind(&source.ret) {
        ResultAbi::Scalar(k)
    } else {
        ResultAbi::Hidden {
            shape: CopyShape::new(&source.ret)?,
            wire: wire(0)?,
            sentinel: 0,
        }
    };
    let hidden = usize::from(result.hidden());
    let mut formal_ids = BTreeSet::new();
    let mut lanes = vec![];
    let mut formals = vec![];
    for (formal, &local) in source.params.iter().enumerate() {
        if !formal_ids.insert(local) || source.locals.get(local).is_none_or(|l| l.mutable) {
            return Err(err("original immutable formal absent or aliased"));
        }
        let shape = locals[local].clone();
        let first = lanes.len();
        for (projection, &k) in shape.lanes().iter().enumerate() {
            let source_word = lanes.len();
            let ordinal = hidden + source_word;
            lanes.push(Lane {
                formal,
                local,
                projection,
                source_word,
                kind: k,
                ordinal,
                wire: wire(ordinal)?,
            });
        }
        formals.push(Formal {
            local,
            shape,
            first,
        });
    }
    let wire_words = hidden + lanes.len();
    let guards = source
        .requires
        .iter()
        .map(|e| {
            if e.ty != Ty::Bool {
                return Err(err("original requires not Bool"));
            }
            Ok(Guard {
                source: e,
                predicate: Predicate::check(e, &formals, 0).ok(),
            })
        })
        .collect::<R<Vec<_>>>()?;
    let mut blocks = vec![];
    for (id, b) in source.blocks.iter().enumerate() {
        let live = !caller.abi.block_unreachable(&source.name, id);
        let successors = match &b.terminator {
            Terminator::Goto(to) => vec![*to],
            Terminator::Branch {
                then_block,
                else_block,
                ..
            } => vec![*then_block, *else_block],
            _ => vec![],
        };
        if successors.iter().any(|&to| to >= source.blocks.len()) {
            return Err(err("original stored CFG target absent"));
        }
        let mut checks = vec![];
        for (site, s) in b.statements.iter().enumerate() {
            if let Statement::Check { id, .. } = s {
                let checked = caller.abi.check_proved(&source.name, *id);
                if live && !checked {
                    return Err(err("unproved original reachable check"));
                }
                checks.push((site, checked));
            }
        }
        blocks.push(Block {
            id,
            source: b,
            live,
            successors,
            checks,
        });
    }
    Ok(Frame {
        identity,
        source,
        locals,
        formals,
        lanes,
        result,
        wire_words,
        guards,
        blocks,
    })
}
fn audit_call_depth(
    id: usize,
    calls: &[Call<'_>],
    active: &mut BTreeSet<usize>,
    done: &mut BTreeMap<usize, usize>,
) -> R<usize> {
    if let Some(&depth) = done.get(&id) {
        return Ok(depth);
    }
    if !active.insert(id) || active.len() > 16 {
        return Err(err(
            "recursive or excessive original conditional call depth",
        ));
    }
    let mut depth = 1;
    for c in calls.iter().filter(|c| c.caller.source == id) {
        depth = depth.max(1 + audit_call_depth(c.callee.source, calls, active, done)?);
        if depth > 16 {
            return Err(err("original conditional call chain exceeds budget"));
        }
    }
    active.remove(&id);
    done.insert(id, depth);
    Ok(depth)
}

pub(super) fn prepare(proof: &VerifiedStreamTransition) -> R<Plan<'_>> {
    let caller = stream::prepare(proof)?;
    let program = caller.abi.program();
    if program.functions.len() > 64 {
        return Err(err("original closure exceeds body budget"));
    }
    let names = program
        .functions
        .iter()
        .enumerate()
        .map(|(i, f)| (f.name.as_str(), i))
        .collect::<BTreeMap<_, _>>();
    if names.len() != program.functions.len() {
        return Err(err("duplicate original identity"));
    }
    let roots = [
        Identity {
            source: caller.abi.init_index(),
            observer: 0,
        },
        Identity {
            source: caller.abi.step_index(),
            observer: 1,
        },
    ];
    let identities = caller
        .local_symbols
        .iter()
        .map(|(source, symbol)| {
            let observer = symbol
                .strip_prefix("rable_fn_")
                .and_then(|n| n.parse::<usize>().ok())
                .ok_or_else(|| err("invalid observer local identity"))?;
            let identity = Identity {
                source: *source,
                observer,
            };
            if identity.symbol() != *symbol {
                return Err(err("nonexact observer local identity"));
            }
            Ok((*source, identity))
        })
        .collect::<R<BTreeMap<_, _>>>()?;
    let mut frames = BTreeMap::new();
    for (&id, &identity) in &identities {
        frames.insert(id, frame(&caller, identity)?);
    }
    let entries = caller.abi.entries();
    if !frames
        .values()
        .any(|f| std::ptr::eq(f.source, entries.original_step))
    {
        return Err(err("original step identity absent"));
    }
    for (&root, helper) in roots.iter().zip(&caller.helpers) {
        let f = frames
            .get(&root.source)
            .ok_or_else(|| err("original callback root absent"))?;
        if f.identity != root
            || !std::ptr::eq(f.source, helper.body)
            || f.wire_words != helper.args.len()
            || f.identity.symbol() != helper.symbol
        {
            return Err(err("exact callback root and helper differ"));
        }
        let ResultAbi::Hidden {
            shape,
            wire: result_wire,
            sentinel,
        } = &f.result
        else {
            return Err(err("root aggregate result absent"));
        };
        if shape.ty() != &f.source.ret
            || *result_wire != Wire::Reg(0)
            || *sentinel != 0
            || shape.word_count() != helper.result.words
        {
            return Err(err("exact hidden callback result shape differs"));
        }
        let n = caller.state.len();
        let expected = match helper.role {
            Role::Init => caller.state.clone(),
            Role::Step => caller
                .state
                .iter()
                .copied()
                .chain([
                    kind(&Ty::U64)?,
                    kind(&Ty::U64)?,
                    kind(&Ty::U64)?,
                    kind(&Ty::U8)?,
                    WordKind::Bool,
                ])
                .collect(),
        };
        if shape.lanes() != expected {
            return Err(err("callback result lane order differs"));
        }
        for (ordinal, (arg, transport)) in helper.args.iter().enumerate() {
            let w = match transport {
                Transport::Register(r) => {
                    if super::asm::Register::sysv_argument(ordinal).ok() != Some(*r) {
                        return Err(err("caller register order differs"));
                    }
                    Wire::Reg(ordinal)
                }
                Transport::Stack { caller, callee } => Wire::Stack {
                    caller_rsp: *caller,
                    callee_rbp: *callee,
                },
            };
            if w != wire(ordinal)? {
                return Err(err("caller wire geometry differs"));
            }
            match arg {
                Arg::Hidden(region) if ordinal == 0 && *region == helper.result => {}
                Arg::State { lane, kind }
                    if ordinal == lane + 1
                        && f.lanes.get(ordinal - 1).is_some_and(|l| {
                            l.kind == *kind && l.formal == 0 && l.projection == *lane
                        }) => {}
                Arg::Line { lane, kind }
                    if ordinal == n + 1 + lane
                        && f.lanes.get(ordinal - 1).is_some_and(|l| {
                            l.kind == *kind && l.formal == lane + 1 && l.projection == 0
                        }) => {}
                _ => return Err(err("exact caller argument source lane differs")),
            }
        }
    }
    let mut calls = vec![];
    let mut pending = vec![Pending::CheckedCompanion];
    for f in frames.values() {
        if f.wire_words > 6 {
            pending.push(Pending::StackIngress(f.identity));
        }
        if f.guards
            .iter()
            .any(|g| g.source.kind != ExprKind::Bool(true))
        {
            pending.push(Pending::RequiresGuard(f.identity));
        }
        for (i, g) in f.guards.iter().enumerate() {
            if g.predicate.is_none() {
                pending.push(Pending::UnsupportedRequires(f.identity, i));
            }
        }
        for b in &f.blocks {
            if b.source.decreases.is_some() {
                pending.push(Pending::RankedLoop(f.identity, b.id));
            }
            for (statement, s) in b.source.statements.iter().enumerate() {
                if let Statement::Call {
                    dest,
                    function,
                    args,
                } = s
                {
                    let callee = names
                        .get(function.as_str())
                        .and_then(|id| frames.get(id))
                        .ok_or_else(|| err("original stored call outside exact closure"))?;
                    if f.locals
                        .get(*dest)
                        .is_none_or(|d| d.ty() != &callee.source.ret)
                        || args.len() != callee.formals.len()
                        || args
                            .iter()
                            .zip(&callee.formals)
                            .any(|(a, p)| &a.ty != p.shape.ty())
                    {
                        return Err(err("exact nominal source call arguments/result differ"));
                    }
                    if callee.result.hidden()
                        || callee.formals.iter().any(|p| kind(p.shape.ty()).is_err())
                    {
                        pending.push(Pending::AggregateCall(f.identity, b.id, statement));
                    }
                    calls.push(Call {
                        caller: f.identity,
                        block: b.id,
                        statement,
                        source: s,
                        callee: callee.identity,
                        destination: *dest,
                        arguments: args,
                        requires: &callee.source.requires,
                        live: b.live,
                    });
                }
            }
        }
    }
    let mut done = BTreeMap::new();
    for root in roots {
        audit_call_depth(root.source, &calls, &mut BTreeSet::new(), &mut done)?;
    }
    if done.len() != frames.len() {
        return Err(err("exact stored closure identity mismatch"));
    }
    Ok(Plan {
        caller,
        roots,
        frames,
        calls,
        pending,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::verify_pure_stream_transition;
    use rable_mir::{RawModuleUnit, pure_line_io as line, pure_stream_transition};
    const SOURCE: &str = r#"
struct State{count:u8,tag:i8,small:i16,medium:i32,wide:i64,mark:u16,top:u64,flag:bool}
struct Report{lo:u64,hi:u64,used:u64}
struct Step{next:State,report:Report,status:u8,stop:bool}
#[verified] #[total] fn unused(a:u8)->u8 ensures{result==a}{return a;}
#[verified] #[total] fn tick(a:u8)->u8 requires{a<32} ensures{result==a+1}{return a+1;}
#[verified] #[total] fn rank()->u8 ensures{result==0}{
    let mut i:u8=2;
    while i>0 invariant{i<=2} decreases{i}{ i=i-1; }
    return i;
}
#[verified] #[total] fn stream_init()->State ensures{result.count==0}{
    return new State{count:0,tag:-128,small:-32768,medium:-2147483648,wide:-9223372036854775808,mark:65535,top:18446744073709551615,flag:true};
}
#[verified] #[total] fn stream_step(s:State,lo:u64,hi:u64,used:u64,kind:u8)->Step requires{s.count<=32} requires{used<=16&&kind<=4} ensures{result.next.count<=32}{
    let mut count:u8=s.count;
    if count<32{ count=tick(count); }
    let mut next=s; next.count=count;next.flag=!s.flag;
    let a:[u8;2]=[rank(),0];
    return new Step{next,report:new Report{lo,hi,used},status:a[0],stop:kind==0&&used==1&&lo==88};
}
"#;
    fn proof() -> VerifiedStreamTransition {
        let units = vec![RawModuleUnit {
            path: vec![],
            offset: 0,
            file: rable_syntax::parse_project_module(SOURCE).unwrap(),
        }];
        verify_pure_stream_transition(&pure_stream_transition::lower_project(units).unwrap())
            .unwrap()
    }
    #[test]
    fn exact_original_root_lanes_symbols_guards_and_ranked_cfg() {
        let proof = proof();
        let p = prepare(&proof).unwrap();
        let program = p.caller.abi.program();
        assert!(std::ptr::eq(p.caller.proof, &proof));
        assert_eq!(p.roots.map(Identity::symbol), ["rable_fn_0", "rable_fn_1"]);
        assert!(p.require_own_companion().is_err());
        assert_eq!(p.frames.len(), 5);
        assert!(p.frames.values().all(|f| f.source.name != "unused"));
        let order = p
            .roots
            .iter()
            .map(|r| r.source)
            .chain((0..program.functions.len()).filter(|i| !p.roots.iter().any(|r| r.source == *i)))
            .collect::<Vec<_>>();
        for frame in p.frames.values() {
            assert_eq!(order[frame.identity.observer], frame.identity.source);
        }
        let f = &p.frames[&p.roots[1].source];
        assert_eq!(f.wire_words, 13);
        assert_eq!(f.lanes.len(), 12);
        assert_eq!(
            f.lanes[11].wire,
            Wire::Stack {
                caller_rsp: 48,
                callee_rbp: 64
            }
        );
        assert!(
            matches!(&f.result,ResultAbi::Hidden{shape,wire:Wire::Reg(0),sentinel:0} if shape.ty()==p.caller.result_type && shape.word_count()==13)
        );
        assert_eq!(p.caller.frame.outgoing.words, 8);
        let mut words = vec![
            0,
            (-128i64) as u64,
            (-32768i64) as u64,
            (-2147483648i64) as u64,
            i64::MIN as u64,
            65535,
            u64::MAX,
            1,
            0,
            0,
            0,
            0,
        ];
        assert!(f.domain(&words).unwrap());
        for discriminator in [
            line::LF,
            line::PARTIAL_EOF,
            line::EMPTY_EOF,
            line::OVERLONG,
            line::READ_ERROR,
            255,
        ] {
            for used in [0, 1, 16, 17] {
                words[10] = used;
                words[11] = u64::from(discriminator);
                let expected = used <= 16
                    && match discriminator {
                        line::LF | line::READ_ERROR => true,
                        line::PARTIAL_EOF => used > 0,
                        line::OVERLONG => used == 16,
                        _ => false,
                    };
                assert_eq!(f.domain(&words).unwrap(), expected);
            }
        }
        words[10] = 0;
        words[11] = 0;
        words[0] = 33;
        assert!(!f.domain(&words).unwrap());
        words[0] = 0;
        words[1] = 128;
        assert!(f.domain(&words).is_err());
        assert!(f.domain(&words[..11]).is_err());
        for frame in p.frames.values() {
            assert!(std::ptr::eq(
                frame.source,
                &program.functions[frame.identity.source]
            ));
            for b in &frame.blocks {
                assert!(std::ptr::eq(b.source, &frame.source.blocks[b.id]));
                assert_eq!(
                    b.live,
                    !p.caller.abi.block_unreachable(&frame.source.name, b.id)
                );
                assert!(b.successors.iter().all(|&id| id < frame.blocks.len()));
                assert!(b.checks.iter().all(|&(_, checked)| !b.live || checked));
            }
            for (g, e) in frame.guards.iter().zip(&frame.source.requires) {
                assert!(std::ptr::eq(g.source, e));
            }
        }
        let rank = p.frames.values().find(|f| f.source.name == "rank").unwrap();
        assert!(matches!(rank.result,ResultAbi::Scalar(k) if k == kind(&Ty::U8).unwrap()));
        assert!(p.pending.iter().any(|v|matches!(v,Pending::RankedLoop(id,b) if *id==rank.identity && rank.blocks[*b].source.decreases.is_some())));
        assert!(p.pending.contains(&Pending::StackIngress(f.identity)));
        assert!(p.calls.iter().any(|c| c.caller == f.identity
            && p.frames[&c.callee.source].source.name == "stream_step"
            && c.live));
        for call in &p.calls {
            let from = &p.frames[&call.caller.source];
            let to = &p.frames[&call.callee.source];
            assert!(std::ptr::eq(
                call.source,
                &from.source.blocks[call.block].statements[call.statement]
            ));
            assert!(std::ptr::eq(call.requires, to.source.requires.as_slice()));
            assert_eq!(from.locals[call.destination].ty(), &to.source.ret);
            assert_eq!(call.arguments.len(), to.formals.len());
        }
    }
}
