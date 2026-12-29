//! Source-only catalog of the original checked LineExit/LineReport normalized
//! ordinary callback closure. No synthetic graph, old gate expansion, machine
//! emission, or I/O admission. Preserve real requires and aggregate blockers.
use super::word_width::{MathValue, WordKind};
#[cfg(any(test, feature = "own-o0-line-report-model"))]
use rable_logic::LineReportStatusProof;
use rable_logic::{LineAbiObservation, LineExitProof, VerifiedProgram};
use rable_mir::{BinOp, Expr, ExprKind, Function, Statement, Terminator, Ty, UnOp};
use rable_semantics::bounded_line_reference::{LineObservation, ReadOutcome, observe};
use std::collections::{BTreeMap, BTreeSet};
type R<T> = Result<T, String>;
fn err(s: &str) -> String {
    format!("private line callback source plan: {s}")
}
fn word(ty: &Ty) -> R<WordKind> {
    WordKind::from_ty(ty).map_err(|why| format!("{why:?}"))
}

#[derive(Clone, Copy, Debug)]
pub(super) enum Source<'p> {
    Exit(&'p LineExitProof),
    #[cfg(any(test, feature = "own-o0-line-report-model"))]
    Report(&'p LineReportStatusProof),
}
impl<'p> Source<'p> {
    fn ordinary(self) -> R<&'p VerifiedProgram> {
        match self {
            Self::Exit(p) => p.checked_ordinary(),
            #[cfg(any(test, feature = "own-o0-line-report-model"))]
            Self::Report(p) => p.checked_ordinary(),
        }
    }
    fn formals(self) -> Vec<Ty> {
        let mut params = vec![Ty::U64, Ty::U64, Ty::U64, Ty::U8];
        #[cfg(any(test, feature = "own-o0-line-report-model"))]
        if matches!(self, Self::Report(_)) {
            params.push(Ty::U8);
        }
        params.push(Ty::Bool);
        params
    }
}
/// A total, finite predicate subset for exact scalar parameter ingress. This
/// is not a satisfaction certificate and cannot rewrite the original body.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum Predicate {
    Argument {
        position: usize,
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
            Self::Argument { kind, .. } | Self::Constant { kind, .. } => *kind,
            _ => WordKind::Bool,
        }
    }
    fn prepare(f: &Function, e: &Expr, depth: usize) -> R<Self> {
        if depth > 64 {
            return Err(err("domain predicate expression depth"));
        }
        let kind = word(&e.ty)?;
        let p = match &e.kind {
            ExprKind::Local(id) => {
                let position = f
                    .params
                    .iter()
                    .position(|p| p == id)
                    .ok_or_else(|| err("domain predicate nonformal local"))?;
                if f.locals.get(*id).is_none_or(|l| l.ty != e.ty || l.mutable) {
                    return Err(err("domain formal type/mutability differs"));
                }
                Self::Argument { position, kind }
            }
            ExprKind::Int(n) => Self::Constant {
                kind,
                bits: kind
                    .encode(MathValue::Integer(*n))
                    .map_err(|why| format!("{why:?}"))?,
            },
            ExprKind::Bool(b) => Self::Constant {
                kind,
                bits: kind
                    .encode(MathValue::Bool(*b))
                    .map_err(|why| format!("{why:?}"))?,
            },
            ExprKind::Binary(op, l, r)
                if matches!(
                    op,
                    BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
                ) =>
            {
                let lhs = Box::new(Self::prepare(f, l, depth + 1)?);
                let rhs = Box::new(Self::prepare(f, r, depth + 1)?);
                if lhs.kind() != rhs.kind()
                    || kind != WordKind::Bool
                    || (lhs.kind() == WordKind::Bool && !matches!(op, BinOp::Eq | BinOp::Ne))
                {
                    return Err(err("domain compare typed operands differ"));
                }
                Self::Compare {
                    op: *op,
                    kind: lhs.kind(),
                    lhs,
                    rhs,
                }
            }
            ExprKind::Binary(op, l, r) if matches!(op, BinOp::And | BinOp::Or) => {
                let lhs = Box::new(Self::prepare(f, l, depth + 1)?);
                let rhs = Box::new(Self::prepare(f, r, depth + 1)?);
                if lhs.kind() != WordKind::Bool
                    || rhs.kind() != WordKind::Bool
                    || kind != WordKind::Bool
                {
                    return Err(err("domain boolean operands differ"));
                }
                if *op == BinOp::And {
                    Self::And(lhs, rhs)
                } else {
                    Self::Or(lhs, rhs)
                }
            }
            ExprKind::Unary(UnOp::Not, x) => {
                let x = Box::new(Self::prepare(f, x, depth + 1)?);
                if kind != WordKind::Bool || x.kind() != WordKind::Bool {
                    return Err(err("domain logical negation type differs"));
                }
                Self::Not(x)
            }
            _ => return Err(err("domain predicate outside total scalar subset")),
        };
        if p.kind() != kind {
            return Err(err("domain result type differs"));
        }
        Ok(p)
    }
    fn evaluate(&self, args: &[u64]) -> R<u64> {
        Ok(match self {
            Self::Argument { position, kind } => {
                let bits = *args
                    .get(*position)
                    .ok_or_else(|| err("domain argument absent"))?;
                if !kind.canonical(bits) {
                    return Err(err("domain argument noncanonical"));
                }
                bits
            }
            Self::Constant { bits, .. } => *bits,
            Self::Compare { op, kind, lhs, rhs } => kind
                .compare(*op, lhs.evaluate(args)?, rhs.evaluate(args)?)
                .map_err(|why| format!("{why:?}"))?,
            Self::And(a, b) => u64::from(a.evaluate(args)? == 1 && b.evaluate(args)? == 1),
            Self::Or(a, b) => u64::from(a.evaluate(args)? == 1 || b.evaluate(args)? == 1),
            Self::Not(a) => u64::from(a.evaluate(args)? == 0),
        })
    }
}
#[derive(Debug)]
pub(super) struct Contract<'p> {
    pub(super) source: &'p Expr,
    pub(super) predicate: Option<Predicate>,
}
#[derive(Debug)]
pub(super) struct Frame<'p> {
    pub(super) id: usize,
    pub(super) source: &'p Function,
    pub(super) contracts: Vec<Contract<'p>>,
    pub(super) nonscalar: Vec<usize>,
    pub(super) aggregate_result: bool,
    pub(super) cyclic: bool,
}
impl Frame<'_> {
    /// A future guarded machine entry must check all full scalar formals and
    /// then these original ordered requirements, never assume a domain just
    /// because the old ordinary proof marks a body path unreachable.
    pub(super) fn domain(&self, words: &[u64]) -> R<bool> {
        if self.source.params.len() != words.len() {
            return Err(err("domain arity differs"));
        }
        for (&formal, &bits) in self.source.params.iter().zip(words) {
            if !word(&self.source.locals[formal].ty)?.canonical(bits) {
                return Err(err("domain ingress noncanonical"));
            }
        }
        for c in &self.contracts {
            let p = c
                .predicate
                .as_ref()
                .ok_or_else(|| err("unsupported original requires"))?;
            if p.evaluate(words)? != 1 {
                return Ok(false);
            }
        }
        Ok(true)
    }
}
#[derive(Debug)]
pub(super) struct Call<'p> {
    pub(super) caller: usize,
    pub(super) block: usize,
    pub(super) statement: usize,
    pub(super) callee: usize,
    pub(super) destination: usize,
    pub(super) arguments: &'p [Expr],
    pub(super) requires: &'p [Expr],
    pub(super) live: bool,
    pub(super) aggregate: bool,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum Blocker {
    ParameterizedRoot,
    RequiresGuard(usize),
    UnsupportedContract(usize, usize),
    NonScalarFrame(usize),
    AggregateCall(usize, usize, usize),
    CyclicCfg(usize),
}
#[derive(Debug)]
pub(super) struct Plan<'p> {
    pub(super) source: Source<'p>,
    pub(super) ordinary: &'p VerifiedProgram,
    pub(super) selected: usize,
    pub(super) frames: BTreeMap<usize, Frame<'p>>,
    pub(super) calls: Vec<Call<'p>>,
    pub(super) blockers: Vec<Blocker>,
}
fn successors(f: &Function, id: usize) -> R<Vec<usize>> {
    let b = f
        .blocks
        .get(id)
        .ok_or_else(|| err("source successor absent"))?;
    Ok(match &b.terminator {
        Terminator::Goto(to) => vec![*to],
        Terminator::Branch {
            then_block,
            else_block,
            ..
        } => vec![*then_block, *else_block],
        Terminator::Return(_) | Terminator::Unreachable => vec![],
    })
}
fn cyclic(f: &Function) -> R<bool> {
    fn visit(
        f: &Function,
        id: usize,
        active: &mut BTreeSet<usize>,
        done: &mut BTreeSet<usize>,
    ) -> R<bool> {
        if done.contains(&id) {
            return Ok(false);
        }
        if !active.insert(id) {
            return Ok(true);
        }
        for next in successors(f, id)? {
            if visit(f, next, active, done)? {
                return Ok(true);
            }
        }
        active.remove(&id);
        done.insert(id);
        Ok(false)
    }
    let mut done = BTreeSet::new();
    for id in 0..f.blocks.len() {
        if visit(f, id, &mut BTreeSet::new(), &mut done)? {
            return Ok(true);
        }
    }
    Ok(false)
}
pub(super) fn prepare(source: Source<'_>) -> R<Plan<'_>> {
    let ordinary = source.ordinary()?;
    let functions = &ordinary.program().functions;
    let fixed = rable_mir::freestanding_scalar_entry(ordinary.program(), "main")?;
    let selected = functions
        .iter()
        .position(|f| std::ptr::eq(f, fixed))
        .ok_or_else(|| err("exact normalized main absent"))?;
    match source {
        Source::Exit(p) => {
            if p.abi().plan().entry_index() != selected || p.abi().plan().checked_entry()? != fixed
            {
                return Err(err("exact original line exit entry differs"));
            }
        }
        #[cfg(any(test, feature = "own-o0-line-report-model"))]
        Source::Report(_) => {}
    }
    if fixed.ret != Ty::U64
        || !fixed.total
        || !fixed.verified
        || !fixed.requires.is_empty()
        || fixed.params.len() != source.formals().len()
        || fixed
            .params
            .iter()
            .zip(source.formals())
            .any(|(&id, ty)| fixed.locals.get(id).is_none_or(|l| l.ty != ty || l.mutable))
    {
        return Err(err("exact normalized entry role shape differs"));
    }
    if functions.len() > 64 {
        return Err(err("original graph outside private plan extent"));
    }
    let names = functions
        .iter()
        .enumerate()
        .map(|(i, f)| (f.name.as_str(), i))
        .collect::<BTreeMap<_, _>>();
    if names.len() != functions.len() {
        return Err(err("ambiguous original graph identity"));
    }
    let mut frames = BTreeMap::new();
    let mut calls = vec![];
    let mut blockers = vec![Blocker::ParameterizedRoot];
    let mut queued = vec![selected];
    while let Some(id) = queued.pop() {
        if frames.contains_key(&id) {
            continue;
        }
        let f = &functions[id];
        if !f.verified
            || !f.total
            || f.blocks.is_empty()
            || f.blocks.len() > 256
            || f.entry >= f.blocks.len()
            || f.locals.len() > 256
            || f.blocks.iter().map(|b| b.statements.len()).sum::<usize>() > 4096
            || f.params.iter().collect::<BTreeSet<_>>().len() != f.params.len()
        {
            return Err(err("original function trust/shape bound"));
        }
        let mut contracts = vec![];
        for (index, e) in f.requires.iter().enumerate() {
            if e.ty != Ty::Bool {
                return Err(err("requires is not Bool"));
            }
            let predicate = Predicate::prepare(f, e, 0).ok();
            if predicate.is_none() {
                blockers.push(Blocker::UnsupportedContract(id, index));
            }
            contracts.push(Contract {
                source: e,
                predicate,
            });
        }
        if f.requires.iter().any(|e| e.kind != ExprKind::Bool(true)) {
            blockers.push(Blocker::RequiresGuard(id));
        }
        let nonscalar = f
            .locals
            .iter()
            .enumerate()
            .filter(|(_, l)| word(&l.ty).is_err())
            .map(|(i, _)| i)
            .collect::<Vec<_>>();
        let aggregate_result = word(&f.ret).is_err();
        if !nonscalar.is_empty() || aggregate_result {
            blockers.push(Blocker::NonScalarFrame(id));
        }
        let cyclic = cyclic(f)?;
        if cyclic {
            blockers.push(Blocker::CyclicCfg(id));
        }
        for (block, b) in f.blocks.iter().enumerate() {
            let live = !ordinary.block_unreachable(&f.name, block);
            for (statement, s) in b.statements.iter().enumerate() {
                match s {
                    Statement::Call {
                        function,
                        args,
                        dest,
                    } => {
                        let callee = *names
                            .get(function.as_str())
                            .ok_or_else(|| err("original call target absent"))?;
                        let g = &functions[callee];
                        if callee == selected
                            || args.len() != g.params.len()
                            || f.locals.get(*dest).is_none_or(|l| l.ty != g.ret)
                            || args
                                .iter()
                                .zip(&g.params)
                                .any(|(a, &p)| g.locals.get(p).is_none_or(|l| l.ty != a.ty))
                        {
                            return Err(err("original typed call target/arguments/result differ"));
                        }
                        let aggregate =
                            word(&g.ret).is_err() || args.iter().any(|a| word(&a.ty).is_err());
                        if aggregate {
                            blockers.push(Blocker::AggregateCall(id, block, statement));
                        }
                        queued.push(callee);
                        calls.push(Call {
                            caller: id,
                            block,
                            statement,
                            callee,
                            destination: *dest,
                            arguments: args,
                            requires: &g.requires,
                            live,
                            aggregate,
                        });
                    }
                    Statement::Check { id: check, .. }
                        if live && !ordinary.check_proved(&f.name, *check) =>
                    {
                        return Err(err("live exact check not proved"));
                    }
                    _ => {}
                }
            }
        }
        frames.insert(
            id,
            Frame {
                id,
                source: f,
                contracts,
                nonscalar,
                aggregate_result,
                cyclic,
            },
        );
    }
    // Include all stored call sites, even proof-dead, in recursive graph rejection.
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
            return Err(err("recursive or deeply nested original closure"));
        }
        for c in calls.iter().filter(|c| c.caller == id) {
            visit(c.callee, calls, active, done)?;
        }
        active.remove(&id);
        done.insert(id);
        Ok(())
    }
    visit(selected, &calls, &mut BTreeSet::new(), &mut BTreeSet::new())?;
    Ok(Plan {
        source,
        ordinary,
        selected,
        frames,
        calls,
        blockers,
    })
}
/// Sealed first scalar line callback: no aggregate, unsupported contract or
/// cyclic CFG enters the specialized emitter. Old selected/main admission is
/// intentionally not widened. A real line source proof is the only constructor.
#[derive(Debug)]
pub(super) struct ScalarLine<'p> {
    plan: Plan<'p>,
}
impl<'p> ScalarLine<'p> {
    pub(super) fn new(source: Source<'p>) -> R<Self> {
        let plan = prepare(source)?;
        if plan.frames.len() > 16
            || plan
                .blockers
                .iter()
                .any(|b| !matches!(b, Blocker::ParameterizedRoot | Blocker::RequiresGuard(_)))
        {
            return Err(err(
                "original line callback requires unsupported aggregate/control/contract parity",
            ));
        }
        // Preserve the original scalar frame and stored original call
        // identities even when this closure is selected by the normal API.
        if plan
            .frames
            .values()
            .any(|f| !f.nonscalar.is_empty() || f.aggregate_result || f.cyclic)
        {
            return Err(err("non-scalar original selected frame"));
        }
        for c in &plan.calls {
            let from = plan
                .frames
                .get(&c.caller)
                .ok_or_else(|| err("original call frame absent"))?;
            let to = plan
                .frames
                .get(&c.callee)
                .ok_or_else(|| err("original callee frame absent"))?;
            let Some(Statement::Call {
                function,
                args,
                dest,
            }) = from
                .source
                .blocks
                .get(c.block)
                .and_then(|b| b.statements.get(c.statement))
            else {
                return Err(err("original stored call statement absent"));
            };
            if c.aggregate
                || *function != to.source.name
                || *dest != c.destination
                || !std::ptr::eq(args.as_slice(), c.arguments)
                || !std::ptr::eq(to.source.requires.as_slice(), c.requires)
            {
                return Err(err("original scalar call identity differs"));
            }
        }
        Ok(Self { plan })
    }
    pub(super) fn plan(&self) -> &Plan<'p> {
        &self.plan
    }
    pub(super) fn frame(&self, id: usize) -> R<&Frame<'p>> {
        self.plan
            .frames
            .get(&id)
            .ok_or_else(|| err("selected scalar line frame absent"))
    }
    pub(super) fn scratch_words(&self, id: usize) -> R<usize> {
        fn scratch(p: &Predicate) -> usize {
            match p {
                Predicate::Compare { lhs, rhs, .. } => 1.max(scratch(lhs)).max(1 + scratch(rhs)),
                Predicate::And(a, b) | Predicate::Or(a, b) => scratch(a).max(scratch(b)),
                Predicate::Not(a) => scratch(a),
                _ => 0,
            }
        }
        self.frame(id)?
            .contracts
            .iter()
            .map(|c| {
                c.predicate
                    .as_ref()
                    .map(scratch)
                    .ok_or_else(|| err("missing exact contract predicate"))
            })
            .try_fold(0usize, |n, s| Ok(n.max(s?)))
    }
}
#[derive(Debug, Eq, PartialEq)]
pub(super) struct Observation<'a> {
    pub(super) input: LineObservation<'a>,
    pub(super) fields: Vec<u64>,
    pub(super) calls: Vec<(Vec<u64>, u64)>,
    #[cfg(any(test, feature = "own-o0-line-report-model"))]
    pub(super) target: Vec<u8>,
}
impl Plan<'_> {
    /// Compare original source continuation, original normalized checked ABI,
    /// and independent bounded-line schedule. This is diagnostic only; no
    /// emitted callback may use the finite observed values as a lookup table.
    pub(super) fn observe<'r>(&self, replies: &'r [ReadOutcome]) -> R<Observation<'r>> {
        let input = observe(replies).map_err(|_| err("incomplete original framing replies"))?;
        let tuple = [
            input.lo,
            input.hi,
            u64::from(input.used),
            u64::from(input.kind.code()),
        ];
        let fields = match self.source {
            Source::Exit(p) => {
                let r = p
                    .source()
                    .interpret(replies)
                    .map_err(|why| format!("{why:?}"))?;
                if r.observation != input
                    || r.result > 255
                    || p.abi().evaluate_words(tuple)? != LineAbiObservation::Value(r.result)
                {
                    return Err(err("original exit source/ABI differs"));
                }
                vec![r.result]
            }
            #[cfg(any(test, feature = "own-o0-line-report-model"))]
            Source::Report(p) => {
                let r = p
                    .source()
                    .interpret(replies)
                    .map_err(|why| format!("{why:?}"))?;
                let o = r.output();
                if *r.input() != input
                    || o.used() > 16
                    || o.status() == rable_logic::REPORT_WRITE_FAILED
                {
                    return Err(err("original report source extent/status differs"));
                }
                let fields = vec![o.lo(), o.hi(), u64::from(o.used()), u64::from(o.status())];
                for (i, &v) in fields.iter().enumerate() {
                    if p.abi()
                        .evaluate_words([tuple[0], tuple[1], tuple[2], tuple[3], i as u64])?
                        != LineAbiObservation::Value(v)
                    {
                        return Err(err("original report selector ABI differs"));
                    }
                }
                fields
            }
        };
        let mut calls = vec![];
        for (i, &value) in fields.iter().enumerate() {
            for inspect in [true, false] {
                let mut args = tuple.to_vec();
                if fields.len() == 4 {
                    args.push(i as u64);
                }
                args.push(u64::from(inspect));
                if !self.frames[&self.selected].domain(&args)? {
                    return Err(err("original normalized root domain rejected exact input"));
                }
                let actual = rable_semantics::execute_scalar_entry(
                    self.ordinary.program(),
                    "main",
                    &args,
                    100_000,
                )?;
                let want = if inspect { 1 } else { value };
                if actual.status != 0 || actual.value != want {
                    return Err(err("original normalized actual query/value differs"));
                }
                calls.push((args, want));
            }
        }
        #[cfg(any(test, feature = "own-o0-line-report-model"))]
        let target = if fields.len() == 4 {
            let mut b = fields[0].to_le_bytes().to_vec();
            b.extend(fields[1].to_le_bytes());
            b.truncate(fields[2] as usize);
            b
        } else {
            vec![]
        };
        Ok(Observation {
            input,
            fields,
            calls,
            #[cfg(any(test, feature = "own-o0-line-report-model"))]
            target,
        })
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use rable_mir::RawModuleUnit;
    fn unit(s: &str) -> Vec<RawModuleUnit> {
        vec![RawModuleUnit {
            path: vec![],
            offset: 0,
            file: rable_syntax::parse_project_module(s).unwrap(),
        }]
    }
    const EXIT: &str = r#"#[verified] fn main()->u64 effects[Io] ensures{result<=255}{let mut lo:u64=0;let mut hi:u64=0;let mut used:u64=0;let kind:u8=io_read_line16(&mut lo,&mut hi,&mut used);return used;}"#;
    const REPORT: &str = include_str!("../../../../examples/line-report/raw_echo.rb");
    #[test]
    fn original_line_exit_has_ordered_nontrivial_domain_and_exact_source_sites() {
        let p = rable_logic::prove_line_exit(
            rable_logic::verify_pure_line_io(
                &rable_mir::pure_line_io::lower_project(unit(EXIT)).unwrap(),
            )
            .unwrap(),
        )
        .unwrap();
        let plan = prepare(Source::Exit(&p)).unwrap();
        assert!(std::ptr::eq(plan.ordinary, p.checked_ordinary().unwrap()));
        let root = &plan.frames[&plan.selected];
        assert_eq!(root.id, plan.selected);
        assert!(root.contracts.is_empty());
        assert_eq!(root.source.params.len(), 5);
        assert!(plan.blockers.contains(&Blocker::ParameterizedRoot));
        assert!(
            super::super::wide_call_catalog::selected_ids(plan.ordinary, plan.selected).is_err()
        );
        let c = plan
            .calls
            .iter()
            .find(|c| c.caller == plan.selected && c.live)
            .unwrap();
        let callee = &plan.frames[&c.callee];
        assert!(plan.blockers.contains(&Blocker::RequiresGuard(c.callee)));
        assert!(callee.nonscalar.is_empty() && !callee.aggregate_result && !callee.cyclic);
        assert!(!c.requires.is_empty());
        assert!(!c.aggregate);
        let Statement::Call { args, dest, .. } =
            &root.source.blocks[c.block].statements[c.statement]
        else {
            panic!()
        };
        assert_eq!(args, c.arguments);
        assert_eq!(*dest, c.destination);
        assert_eq!(c.requires, callee.source.requires);
        assert!(std::ptr::eq(
            callee.contracts[0].source,
            &callee.source.requires[0]
        ));
        for kind in 0..=255 {
            for used in 0..=17 {
                let expected = match kind {
                    0 | 4 => used <= 16,
                    1 => (1..=16).contains(&used),
                    2 => used == 0,
                    3 => used == 16,
                    _ => false,
                };
                assert_eq!(callee.domain(&[u64::MAX, 0, used, kind]).unwrap(), expected);
            }
        }
        assert!(callee.domain(&[0, 0, 0, 256]).is_err());
        for replies in [
            vec![ReadOutcome::Eof],
            vec![ReadOutcome::Error],
            vec![ReadOutcome::Byte(65), ReadOutcome::Eof],
            vec![ReadOutcome::Byte(10), ReadOutcome::Byte(99)],
            vec![ReadOutcome::Byte(255); 17],
        ] {
            let o = plan.observe(&replies).unwrap();
            assert_eq!(o.calls.len(), 2);
            assert_eq!(o.fields[0], u64::from(o.input.used));
        }
    }
    #[test]
    fn original_report_retains_real_aggregate_callee_and_selector_domain() {
        let p = rable_logic::prove_line_report_status(
            rable_logic::verify_pure_line_output(
                &rable_mir::pure_line_output::lower_project(unit(REPORT)).unwrap(),
            )
            .unwrap(),
        )
        .unwrap();
        let plan = prepare(Source::Report(&p)).unwrap();
        assert!(std::ptr::eq(plan.ordinary, p.checked_ordinary().unwrap()));
        assert_eq!(plan.frames[&plan.selected].source.params.len(), 6);
        let c = plan.calls.iter().find(|c| c.aggregate).unwrap();
        assert!(
            plan.blockers
                .contains(&Blocker::AggregateCall(c.caller, c.block, c.statement))
        );
        assert!(plan.frames[&c.callee].aggregate_result);
        assert!(plan.blockers.contains(&Blocker::NonScalarFrame(c.callee)));
        assert!(plan.frames[&c.caller].domain(&[0, 0, 0, 0, 4]) == Ok(false));
        let r = [
            ReadOutcome::Byte(0),
            ReadOutcome::Byte(255),
            ReadOutcome::Byte(10),
            ReadOutcome::Error,
        ];
        let o = plan.observe(&r).unwrap();
        assert_eq!(o.calls.len(), 8);
        assert_eq!(o.fields, [65280, 0, 2, 0]);
        assert_eq!(o.target, [0, 255]);
        assert_eq!(o.input.unused, &r[3..]);
        assert!(plan.observe(&[ReadOutcome::Byte(1)]).is_err());
    }
}
