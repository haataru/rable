//! Original conditional aggregate FileFold ingress. Only the exact private
//! scoped proof, original requires and flattened nominal formal homes are
//! accepted. No ordinary VerifiedProgram is created and no body is executed
//! here. Hidden-result transport remains a separate caller/ABI obligation.
use super::{
    asm::{Assembler, Condition as C, Label, Register as G, StackSlot},
    copy_abi::CopyShape,
    copy_call_abi::{ReturnKind, WirePosition},
    line_contract_emit::condition,
    stream_callback_plan as sc,
    word_width::{MathValue, Signedness, Width, WordKind},
};
#[cfg(any(test, feature = "own-o0-file-fold-model"))]
use super::{copy_lower::selected::fold, file_fold_callback_plan as fc};
use std::collections::BTreeSet;

type R<T> = Result<T, String>;
fn err(s: &str) -> String {
    format!("private conditional fold ingress: {s}")
}
fn asm<T>(r: Result<T, super::asm::AsmError>) -> R<T> {
    r.map_err(|why| format!("{why:?}"))
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum GuardKind {
    Canonical {
        formal: usize,
        lane: usize,
        source_word: usize,
        kind: WordKind,
    },
    Requires {
        index: usize,
    },
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Guard {
    pub(super) kind: GuardKind,
    pub(super) start: usize,
    pub(super) end: usize,
    pub(super) failure: usize,
}
#[derive(Debug, Eq, PartialEq)]
pub(super) struct FoldContractEmission<I> {
    pub(super) identity: I,
    pub(super) start: usize,
    pub(super) end: usize,
    pub(super) guards: Vec<Guard>,
}
#[derive(Clone, Copy)]
struct Home {
    formal: usize,
    lane: usize,
    source_word: usize,
    kind: WordKind,
    slot: StackSlot,
}
struct FormalBinding<'p> {
    position: usize,
    source_start: usize,
    shape: CopyShape<'p>,
}
struct Homes<'p> {
    formals: Vec<FormalBinding<'p>>,
    words: Vec<Home>,
    scratch: Vec<StackSlot>,
}
impl Homes<'_> {
    fn scratch(&self, n: usize) -> R<StackSlot> {
        self.scratch
            .get(n)
            .copied()
            .ok_or_else(|| err("requires evaluation exceeds reserved scratch"))
    }
    fn projected(
        &self,
        formal: usize,
        path: &[usize],
        source_word: usize,
        kind: WordKind,
    ) -> R<StackSlot> {
        let f = self
            .formals
            .get(formal)
            .ok_or_else(|| err("original predicate formal absent"))?;
        let mut shape = f.shape.clone();
        let mut offset = 0usize;
        for &field in path {
            let p = shape.field(field)?;
            offset = offset
                .checked_add(p.offset)
                .ok_or_else(|| err("original nominal field offset overflow"))?;
            shape = p.shape;
        }
        let home = self
            .words
            .get(source_word)
            .ok_or_else(|| err("original predicate lane absent"))?;
        if f.position != formal
            || f.source_start.checked_add(offset) != Some(source_word)
            || shape.lanes() != [kind]
            || home.formal != formal
            || home.lane != offset
            || home.source_word != source_word
            || home.kind != kind
        {
            return Err(err("original nominal predicate path/lane differs"));
        }
        Ok(home.slot)
    }
}

/// One shared guard encoder over the two independently reconstructed
/// conditional source predicate catalogues. No proof conversion occurs.
enum Node<'a, P> {
    Lane {
        formal: usize,
        field_path: &'a [usize],
        source_word: usize,
        kind: WordKind,
    },
    Constant {
        kind: WordKind,
        bits: u64,
    },
    Compare {
        op: rable_mir::BinOp,
        kind: WordKind,
        lhs: &'a P,
        rhs: &'a P,
    },
    And(&'a P, &'a P),
    Or(&'a P, &'a P),
    Not(&'a P),
}
trait PredicateView: Sized {
    fn node(&self) -> Node<'_, Self>;
}
macro_rules! predicate_view {
    ($p:ident) => {
        impl PredicateView for $p::Predicate {
            fn node(&self) -> Node<'_, Self> {
                match self {
                    Self::Lane {
                        formal,
                        field_path,
                        source_word,
                        kind,
                    } => Node::Lane {
                        formal: *formal,
                        field_path,
                        source_word: *source_word,
                        kind: *kind,
                    },
                    Self::Constant { kind, bits } => Node::Constant {
                        kind: *kind,
                        bits: *bits,
                    },
                    Self::Compare { op, kind, lhs, rhs } => Node::Compare {
                        op: *op,
                        kind: *kind,
                        lhs,
                        rhs,
                    },
                    Self::And(l, r) => Node::And(l, r),
                    Self::Or(l, r) => Node::Or(l, r),
                    Self::Not(x) => Node::Not(x),
                }
            }
        }
    };
}
#[cfg(any(test, feature = "own-o0-file-fold-model"))]
predicate_view!(fc);
predicate_view!(sc);

fn expression<P: PredicateView>(
    a: &mut Assembler,
    homes: &Homes<'_>,
    predicate: &P,
    depth: usize,
) -> R<()> {
    match predicate.node() {
        Node::Lane {
            formal,
            field_path,
            source_word,
            kind,
        } => {
            asm(a.load(
                G::Rax,
                homes.projected(formal, field_path, source_word, kind)?,
            ))?;
        }
        Node::Constant { kind, bits } => {
            if !kind.canonical(bits) {
                return Err(err("noncanonical original predicate literal"));
            }
            asm(a.mov_imm(G::Rax, bits))?;
        }
        Node::Compare { op, kind, lhs, rhs } => {
            expression(a, homes, lhs, depth)?;
            asm(a.store(homes.scratch(depth)?, G::Rax))?;
            expression(a, homes, rhs, depth + 1)?;
            asm(a.mov_reg(G::Rcx, G::Rax))?;
            asm(a.load(G::Rax, homes.scratch(depth)?))?;
            asm(a.cmp(G::Rax, G::Rcx))?;
            asm(a.setcc(G::Rax, condition(op, kind)?))?;
        }
        Node::And(l, r) | Node::Or(l, r) => {
            let done = asm(a.new_label())?;
            expression(a, homes, l, depth)?;
            asm(a.test(G::Rax, G::Rax))?;
            asm(a.jcc(
                if matches!(predicate.node(), Node::And(..)) {
                    C::Eq
                } else {
                    C::Ne
                },
                done,
            ))?;
            expression(a, homes, r, depth)?;
            asm(a.bind(done))?;
        }
        Node::Not(x) => {
            expression(a, homes, x, depth)?;
            asm(a.test(G::Rax, G::Rax))?;
            asm(a.setcc(G::Rax, C::Eq))?;
        }
    }
    Ok(())
}
fn bound(a: &mut Assembler, trap: Label, value: u64, cmp: C) -> R<usize> {
    asm(a.mov_imm(G::Rcx, value))?;
    asm(a.cmp(G::Rax, G::Rcx))?;
    let at = a.position();
    asm(a.jcc(cmp, trap))?;
    Ok(at)
}
#[cfg(any(test, feature = "own-o0-file-fold-model"))]
fn graph<'a, 'p>(plan: &'a fc::Plan<'p>, ns: fc::Namespace) -> R<&'a fc::Graph<'p>> {
    match ns {
        fc::Namespace::Fold => Ok(&plan.fold),
        fc::Namespace::Formatter => plan
            .formatter
            .as_ref()
            .ok_or_else(|| err("formatter scoped proof absent")),
    }
}
/// Emit after the exact private ABI ingress has saved all incoming source
/// words. The caller owns the one internal failure label and must bind it to
/// a trap before finalizing. No result or guard observation is a body proof.
#[cfg(any(test, feature = "own-o0-file-fold-model"))]
pub(super) fn guard_fold_entry(
    a: &mut Assembler,
    plan: &fold::Plan<'_>,
    identity: fc::Identity,
    trap: Label,
) -> R<FoldContractEmission<fc::Identity>> {
    let rebound = fc::prepare(plan.original.source)?;
    let source_graph = graph(&rebound, identity.namespace)?;
    let retained_graph = graph(&plan.original, identity.namespace)?;
    let scoped = match identity.namespace {
        fc::Namespace::Fold => &plan.fold,
        fc::Namespace::Formatter => plan
            .formatter
            .as_ref()
            .ok_or_else(|| err("formatter body scope absent"))?,
    };
    let id = identity.source;
    let original = source_graph
        .frames
        .get(&id)
        .ok_or_else(|| err("original scoped guard source absent"))?;
    let retained = retained_graph
        .frames
        .get(&id)
        .ok_or_else(|| err("retained scoped guard source absent"))?;
    let body = scoped
        .bodies
        .get(&id)
        .ok_or_else(|| err("retained scoped body absent"))?;
    let frame = scoped
        .abi
        .frames
        .get(&id)
        .ok_or_else(|| err("retained scoped Copy frame absent"))?;
    if !std::ptr::eq(source_graph.program, retained_graph.program)
        || source_graph.roots != retained_graph.roots
        || original.identity != identity
        || retained.identity != identity
        || body.identity != identity
        || scoped.abi.namespace != identity.namespace
        || !std::ptr::eq(original.source, retained.source)
        || !std::ptr::eq(original.source, body.source)
        || !std::ptr::eq(original.source, frame.source())
        || original.contracts.len() != original.source.requires.len()
        || original.contracts.len() != retained.contracts.len()
        || original
            .contracts
            .iter()
            .zip(&retained.contracts)
            .enumerate()
            .any(|(i, (l, r))| {
                !std::ptr::eq(l.source, r.source)
                    || !std::ptr::eq(l.source, &original.source.requires[i])
                    || l.predicate.is_none()
                    || l.predicate != r.predicate
            })
        || original.formals.len() != frame.parameters().len()
        || original.formals.len() != original.source.params.len()
        || original.formals.len() != retained.formals.len()
        || original.wire_words != retained.wire_words
    {
        return Err(err("exact original proof/body/contract identity differs"));
    }
    let hidden = match (&original.result, frame.result_kind()) {
        (fc::Return::Scalar(a), ReturnKind::Scalar(b)) if a == b => 0,
        (
            fc::Return::Hidden {
                shape,
                ordinal: 0,
                position: fc::WirePosition::Register(0),
                sentinel: 0,
            },
            ReturnKind::Hidden(actual),
        ) if shape.ty() == actual.ty() && shape.lanes() == actual.lanes() => 1,
        _ => return Err(err("original result ABI differs")),
    };
    let mut offsets = BTreeSet::new();
    for (id, local) in original.locals.iter().enumerate() {
        let actual = frame.local_shape(id)?;
        if local.ty() != actual.ty()
            || local.lanes() != actual.lanes()
            || frame.local_bank(id)?.count() != local.word_count()
        {
            return Err(err("original local nominal geometry differs"));
        }
        for lane in 0..local.word_count() {
            if !offsets.insert(frame.local_word(id, lane)?.displacement()) {
                return Err(err("original local homes alias"));
            }
        }
    }
    if hidden == 1 && !offsets.insert(frame.returned_pointer()?.displacement()) {
        return Err(err("hidden result home aliases any source local"));
    }
    let mut words = vec![];
    for (position, ((formal, retained), actual)) in original
        .formals
        .iter()
        .zip(&retained.formals)
        .zip(frame.parameters())
        .enumerate()
    {
        let local = original.source.params[position];
        if formal.position != position
            || formal.local != local
            || formal.source_start != words.len()
            || formal.shape.ty() != actual.shape.ty()
            || formal.shape.lanes() != actual.shape.lanes()
            || actual.formal != local
            || actual.first_wire != hidden + words.len()
            || formal.lanes.len() != actual.lanes.len()
            || formal.shape.word_count() != formal.lanes.len()
            || formal.position != retained.position
            || formal.local != retained.local
            || formal.source_start != retained.source_start
            || formal.shape.ty() != retained.shape.ty()
            || formal.shape.lanes() != retained.shape.lanes()
            || formal.lanes != retained.lanes
        {
            return Err(err("original nominal formal identity/extent differs"));
        }
        for (i, (lane, actual)) in formal.lanes.iter().zip(&actual.lanes).enumerate() {
            let source_word = words.len();
            let ordinal = hidden + source_word;
            let position_ok = match (lane.position, actual.position) {
                (fc::WirePosition::Register(a), WirePosition::Register(b)) => {
                    a == b && a == ordinal && a < 6
                }
                (
                    fc::WirePosition::Stack {
                        outgoing_bytes,
                        incoming_rbp_bytes,
                    },
                    WirePosition::Stack {
                        caller_rsp_offset,
                        callee_rbp_offset,
                    },
                ) => {
                    ordinal >= 6
                        && outgoing_bytes == (ordinal - 6) * 8
                        && incoming_rbp_bytes == outgoing_bytes + 16
                        && outgoing_bytes == caller_rsp_offset
                        && incoming_rbp_bytes == callee_rbp_offset
                }
                _ => false,
            };
            if lane.formal != position
                || lane.local != local
                || lane.lane != i
                || lane.source_word != source_word
                || lane.ordinal != ordinal
                || actual.ordinal != ordinal
                || !position_ok
                || lane.kind != actual.kind
                || lane.kind != formal.shape.lanes()[i]
                || actual.received_in != frame.local_word(local, i)?
            {
                return Err(err("exact original full-word formal transport differs"));
            }
            words.push(Home {
                formal: position,
                lane: i,
                source_word,
                kind: lane.kind,
                slot: actual.received_in,
            });
        }
    }
    if hidden + words.len() != original.wire_words {
        return Err(err("original scoped argument count differs"));
    }
    for i in 0..body.stage_words {
        if !offsets.insert(frame.scratch(i)?.displacement()) {
            return Err(err("complete stage aliases local or hidden pointer"));
        }
    }
    let mut scratch = vec![];
    for i in 0..body.scalar_words {
        let slot = frame.scratch(
            body.stage_words
                .checked_add(i)
                .ok_or_else(|| err("contract scratch overflow"))?,
        )?;
        if !offsets.insert(slot.displacement()) {
            return Err(err("contract scratch aliases local, pointer or stage"));
        }
        scratch.push(slot);
    }
    let homes = Homes {
        formals: original
            .formals
            .iter()
            .map(|f| FormalBinding {
                position: f.position,
                source_start: f.source_start,
                shape: f.shape.clone(),
            })
            .collect(),
        words,
        scratch,
    };
    let predicates = original
        .contracts
        .iter()
        .map(|c| {
            c.predicate
                .as_ref()
                .ok_or_else(|| err("unsupported original scoped requires"))
        })
        .collect::<R<Vec<_>>>()?;
    emit_guard_sequence(a, &homes, &predicates, identity, trap)
}
fn emit_guard_sequence<I, P: PredicateView>(
    a: &mut Assembler,
    homes: &Homes<'_>,
    predicates: &[&P],
    identity: I,
    trap: Label,
) -> R<FoldContractEmission<I>> {
    let start = a.position();
    let mut guards = vec![];
    for home in &homes.words {
        if matches!(
            home.kind,
            WordKind::Integer {
                width: Width::W64,
                ..
            }
        ) {
            continue;
        }
        let begin = a.position();
        asm(a.load(G::Rax, home.slot))?;
        let kind = GuardKind::Canonical {
            formal: home.formal,
            lane: home.lane,
            source_word: home.source_word,
            kind: home.kind,
        };
        let checks = match home.kind {
            WordKind::Bool => vec![(1, C::Above)],
            WordKind::Integer { sign, .. } => {
                let (min, max) = home.kind.bounds().map_err(|why| format!("{why:?}"))?;
                let encode = |v| {
                    home.kind
                        .encode(MathValue::Integer(v))
                        .map_err(|why| format!("{why:?}"))
                };
                if sign == Signedness::Signed {
                    vec![(encode(min)?, C::Less), (encode(max)?, C::Greater)]
                } else {
                    vec![(encode(max)?, C::Above)]
                }
            }
        };
        let mut begin = begin;
        for (value, cmp) in checks {
            let failure = bound(a, trap, value, cmp)?;
            let end = a.position();
            guards.push(Guard {
                kind,
                start: begin,
                end,
                failure,
            });
            begin = end;
        }
    }
    for (index, predicate) in predicates.iter().copied().enumerate() {
        let begin = a.position();
        expression(a, homes, predicate, 0)?;
        asm(a.test(G::Rax, G::Rax))?;
        let failure = a.position();
        asm(a.jcc(C::Eq, trap))?;
        guards.push(Guard {
            kind: GuardKind::Requires { index },
            start: begin,
            end: a.position(),
            failure,
        });
    }
    Ok(FoldContractEmission {
        identity,
        start,
        end: a.position(),
        guards,
    })
}

pub(super) type StreamContractEmission = FoldContractEmission<sc::Identity>;

/// Exact original repeated-stream conditional authority. This does not
/// create a Fold proof, ordinary proof token, or successful callback result.
/// All source lanes must already have been spilled by the checked ingress.
/// The same canonical and ordered predicate encoder is used as FileFold.
pub(super) fn guard_stream_entry(
    a: &mut Assembler,
    plan: &super::copy_lower::selected::stream::Plan<'_>,
    identity: sc::Identity,
    trap: Label,
) -> R<StreamContractEmission> {
    let rebound = sc::prepare(plan.original.caller.proof)?;
    let retained = &plan.original;
    let id = identity.source;
    let original = rebound
        .frames
        .get(&id)
        .ok_or_else(|| err("original stream guard source absent"))?;
    let old = retained
        .frames
        .get(&id)
        .ok_or_else(|| err("retained stream guard source absent"))?;
    let body = plan
        .bodies
        .get(&id)
        .ok_or_else(|| err("retained stream body absent"))?;
    let frame = plan
        .abi
        .frames
        .get(&id)
        .ok_or_else(|| err("retained stream frame absent"))?;
    if !std::ptr::eq(rebound.caller.proof, retained.caller.proof)
        || !std::ptr::eq(rebound.caller.abi.program(), retained.caller.abi.program())
        || rebound.roots != retained.roots
        || rebound.caller.local_symbols != retained.caller.local_symbols
        || original.identity != identity
        || old.identity != identity
        || body.identity != identity
        || !std::ptr::eq(original.source, old.source)
        || !std::ptr::eq(original.source, body.source)
        || !std::ptr::eq(original.source, frame.source())
        || original.guards.len() != original.source.requires.len()
        || original.guards.len() != old.guards.len()
        || original
            .guards
            .iter()
            .zip(&old.guards)
            .enumerate()
            .any(|(i, (l, r))| {
                !std::ptr::eq(l.source, r.source)
                    || !std::ptr::eq(l.source, &original.source.requires[i])
                    || l.predicate.is_none()
                    || l.predicate != r.predicate
            })
        || original.formals.len() != frame.parameters().len()
        || original.formals.len() != original.source.params.len()
        || original.formals.len() != old.formals.len()
        || original.lanes != old.lanes
        || original.wire_words != old.wire_words
        || original.locals.len() != old.locals.len()
        || original.locals.len() != original.source.locals.len()
    {
        return Err(err(
            "exact original stream proof/body/requires identity differs",
        ));
    }
    let hidden = match (&original.result, &old.result, frame.result_kind()) {
        (sc::ResultAbi::Scalar(a), sc::ResultAbi::Scalar(b), ReturnKind::Scalar(c))
            if a == b && b == c =>
        {
            0
        }
        (
            sc::ResultAbi::Hidden {
                shape,
                wire: sc::Wire::Reg(0),
                sentinel: 0,
            },
            sc::ResultAbi::Hidden {
                shape: retained,
                wire: sc::Wire::Reg(0),
                sentinel: 0,
            },
            ReturnKind::Hidden(actual),
        ) if shape.ty() == retained.ty()
            && shape.lanes() == retained.lanes()
            && shape.ty() == actual.ty()
            && shape.lanes() == actual.lanes() =>
        {
            1
        }
        _ => return Err(err("original stream result nominal ABI differs")),
    };
    let mut offsets = BTreeSet::new();
    for (id, (local, old_local)) in original.locals.iter().zip(&old.locals).enumerate() {
        let actual = frame.local_shape(id)?;
        if local.ty() != actual.ty()
            || local.lanes() != actual.lanes()
            || local.ty() != old_local.ty()
            || local.lanes() != old_local.lanes()
            || frame.local_bank(id)?.count() != local.word_count()
        {
            return Err(err("original stream local nominal geometry differs"));
        }
        for lane in 0..local.word_count() {
            if !offsets.insert(frame.local_word(id, lane)?.displacement()) {
                return Err(err("original stream local homes alias"));
            }
        }
    }
    if hidden == 1 && !offsets.insert(frame.returned_pointer()?.displacement()) {
        return Err(err("stream hidden result home aliases source local"));
    }
    let mut words = vec![];
    let mut formals = vec![];
    for (position, ((formal, retained), actual)) in original
        .formals
        .iter()
        .zip(&old.formals)
        .zip(frame.parameters())
        .enumerate()
    {
        let local = original.source.params[position];
        if formal.local != local
            || formal.first != words.len()
            || formal.shape.ty() != actual.shape.ty()
            || formal.shape.lanes() != actual.shape.lanes()
            || actual.formal != local
            || actual.first_wire != hidden + words.len()
            || formal.shape.word_count() != actual.lanes.len()
            || formal.local != retained.local
            || formal.first != retained.first
            || formal.shape.ty() != retained.shape.ty()
            || formal.shape.lanes() != retained.shape.lanes()
        {
            return Err(err(
                "original stream nominal formal identity/extent differs",
            ));
        }
        formals.push(FormalBinding {
            position,
            source_start: formal.first,
            shape: formal.shape.clone(),
        });
        for (i, w) in actual.lanes.iter().enumerate() {
            let source_word = words.len();
            let ordinal = hidden + source_word;
            let l = original
                .lanes
                .get(source_word)
                .ok_or_else(|| err("original stream source lane absent"))?;
            let wire = match l.wire {
                sc::Wire::Reg(r) => WirePosition::Register(r),
                sc::Wire::Stack {
                    caller_rsp,
                    callee_rbp,
                } => WirePosition::Stack {
                    caller_rsp_offset: caller_rsp,
                    callee_rbp_offset: callee_rbp,
                },
            };
            if l.formal != position
                || l.local != local
                || l.projection != i
                || l.source_word != source_word
                || l.ordinal != ordinal
                || l.kind != formal.shape.lanes()[i]
                || w.ordinal != ordinal
                || w.position != wire
                || w.position != WirePosition::new(ordinal)?
                || w.kind != l.kind
                || w.received_in != frame.local_word(local, i)?
            {
                return Err(err("exact original stream canonical formal wire differs"));
            }
            words.push(Home {
                formal: position,
                lane: i,
                source_word,
                kind: l.kind,
                slot: w.received_in,
            });
        }
    }
    if hidden + words.len() != original.wire_words
        || words.len() != original.lanes.len()
        || original.wire_words > 13
    {
        return Err(err("original stream exact bounded argument count differs"));
    }
    for i in 0..body.stage_words {
        if !offsets.insert(frame.scratch(i)?.displacement()) {
            return Err(err("stream complete stage aliases local or pointer"));
        }
    }
    let mut scratch = vec![];
    for i in 0..body.scalar_words {
        let slot = frame.scratch(
            body.stage_words
                .checked_add(i)
                .ok_or_else(|| err("stream contract scratch overflow"))?,
        )?;
        if !offsets.insert(slot.displacement()) {
            return Err(err(
                "stream contract scratch aliases local, pointer or stage",
            ));
        }
        scratch.push(slot);
    }
    let total = body
        .stage_words
        .checked_add(body.scalar_words)
        .ok_or_else(|| err("stream scratch total overflow"))?;
    if frame.scratch(total).is_ok() {
        return Err(err("stream contract exact scratch extent differs"));
    }
    let homes = Homes {
        formals,
        words,
        scratch,
    };
    let predicates = original
        .guards
        .iter()
        .map(|g| {
            g.predicate
                .as_ref()
                .ok_or_else(|| err("unsupported original stream requires"))
        })
        .collect::<R<Vec<_>>>()?;
    emit_guard_sequence(a, &homes, &predicates, identity, trap)
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::file_fold::{verify_fixed_file_fold, verify_fixed_file_fold_report};
    use rable_mir::pure_file_fold::{lower_report_standalone, lower_standalone};
    use rable_semantics::model_linux_elf;
    const SOURCE: &str = include_str!("../../../../examples/bounded-file-fold/main.rb");
    const FORMATTER: &str = r#"struct Report{lo:u64,hi:u64,used:u64}
#[verified] #[total] fn report_digit(check:u64)->u64 ensures{result<=9}{return check%10;}
#[verified] #[total] fn fold_report(s:State)->Report {let lo:u64=2322221545502373235;let hi:u64=729628681037160496+report_digit(s.check);if s.count==0{return new Report{lo:lo,hi:hi,used:0};}if s.count>256{return new Report{lo:lo,hi:hi,used:9};}return new Report{lo:lo,hi:hi,used:16};}"#;
    // A diagnostic guard-only fixture. The continuation sentinel deliberately
    // is not the original function result; no source body claim is made.
    fn diagnostic(
        plan: &fold::Plan<'_>,
        id: fc::Identity,
    ) -> (Vec<u8>, FoldContractEmission<fc::Identity>) {
        let scoped = match id.namespace {
            fc::Namespace::Fold => &plan.fold,
            fc::Namespace::Formatter => plan.formatter.as_ref().unwrap(),
        };
        let frame = &scoped.abi.frames[&id.source];
        let mut a = Assembler::new();
        a.prologue(frame.layout()).unwrap();
        if matches!(frame.result_kind(), ReturnKind::Hidden(_)) {
            a.spill_hidden_ingress(frame).unwrap();
        }
        for lane in frame.parameters().iter().flat_map(|p| &p.lanes) {
            match lane.position {
                WirePosition::Register(i) => a
                    .store(lane.received_in, G::sysv_argument(i).unwrap())
                    .unwrap(),
                WirePosition::Stack { .. } => {
                    a.load_external_stack_word(lane.ordinal).unwrap();
                    a.store(lane.received_in, G::Rax).unwrap();
                }
            }
        }
        let trap = a.new_label().unwrap();
        let metadata = guard_fold_entry(&mut a, plan, id, trap).unwrap();
        a.mov_imm(G::Rax, 73).unwrap();
        a.mov_reg(G::Rdx, G::Rax).unwrap();
        a.mov_imm(G::Rax, 0).unwrap();
        a.epilogue().unwrap();
        let offset = a.position();
        a.bind(trap).unwrap();
        a.trap().unwrap();
        let bytes = a.finish().unwrap();
        for guard in &metadata.guards {
            let at = guard.failure;
            assert!(
                metadata.start <= guard.start
                    && guard.start <= at
                    && at + 6 <= guard.end
                    && guard.end <= metadata.end
            );
            assert_eq!(bytes[at], 0x0f);
            let d = i32::from_le_bytes(bytes[at + 2..at + 6].try_into().unwrap());
            assert_eq!((at + 6) as i64 + i64::from(d), offset as i64);
        }
        assert_eq!(&bytes[offset..], &[0x0f, 0x0b]);
        (bytes, metadata)
    }
    fn observe(plan: &fold::Plan<'_>, id: fc::Identity, args: &[&[u64]]) {
        let (bytes, metadata) = diagnostic(plan, id);
        assert_eq!(metadata.identity, id);
        let source = &graph(&plan.original, id.namespace).unwrap().frames[&id.source];
        assert_eq!(
            metadata
                .guards
                .iter()
                .filter(|g| matches!(g.kind, GuardKind::Requires { .. }))
                .count(),
            source.contracts.len()
        );
        for words in args {
            let mut raw = vec![];
            if matches!(source.result, fc::Return::Hidden { .. }) {
                // Ingress stores the hidden pointer, but these guard-only
                // instructions cannot read it or write through it.
                raw.push(0x1234);
            }
            raw.extend(*words);
            let want = source.domain(words).unwrap_or(false);
            let image = super::super::scalar_object::model_image(&bytes, &raw, 0).unwrap();
            let result = model_linux_elf(&image, 100_000);
            if want {
                assert_eq!(result.unwrap().exit_arg, 73);
            } else {
                let why = result.unwrap_err();
                assert!(why.contains("Ud2"), "unexpected invalid guard path: {why}");
            }
        }
    }
    #[test]
    fn exact_original_state_projection_and_scalar_contract_machine_guard_model() {
        let pure = lower_standalone(&rable_syntax::parse(SOURCE).unwrap()).unwrap();
        let proof = verify_fixed_file_fold(&pure, 4096).unwrap();
        let plan = fold::prepare(fc::Source::Fold(&proof)).unwrap();
        let roots = plan.original.fold_abi().roots();
        let step = plan.original.fold.frames[&roots.step].identity;
        let emitter = super::super::width_emit::Emitter::for_scoped_fold(&plan, step).unwrap();
        assert_eq!(emitter.position(), 0);
        observe(
            &plan,
            step,
            &[
                &[0, 0, 0, 0, 1],
                &[4096, 127, u64::MAX, u64::MAX, 16],
                &[4097, 127, 0, 0, 16],
                &[0, 128, 0, 0, 1],
                &[0, 0, 0, 0, 0],
                &[0, 0, 0, 0, 17],
                &[u64::MAX, 0, 0, 0, 1],
                &[0, u64::MAX, 0, 0, 1],
            ],
        );
        let finish = plan.original.fold.frames[&roots.finish].identity;
        observe(
            &plan,
            finish,
            &[&[0, 127], &[u64::MAX, 0], &[0, 128], &[0, u64::MAX]],
        );
        let helper = plan
            .original
            .fold
            .frames
            .values()
            .find(|f| f.source.name == "add_word")
            .unwrap()
            .identity;
        observe(
            &plan,
            helper,
            &[&[127, u64::MAX, 8], &[0, 0, 0], &[128, 0, 8], &[0, 0, 9]],
        );
    }
    #[test]
    fn separate_formatter_root_nominal_state_requires_and_detached_lane_reject() {
        let src = format!("{SOURCE}\n{FORMATTER}");
        let pure = lower_report_standalone(&rable_syntax::parse(&src).unwrap()).unwrap();
        let proof = verify_fixed_file_fold_report(&pure, 4096).unwrap();
        let mut plan = fold::prepare(fc::Source::Report(&proof)).unwrap();
        let formatter = plan.original.formatter.as_ref().unwrap().roots[0].1;
        observe(
            &plan,
            formatter,
            &[&[4096, 127], &[0, 0], &[4097, 0], &[0, 128]],
        );
        // Same source pointer but altered projected lane must not be usable.
        let frame = plan
            .original
            .formatter
            .as_mut()
            .unwrap()
            .frames
            .get_mut(&formatter.source)
            .unwrap();
        fn alter(p: &mut fc::Predicate) -> bool {
            match p {
                fc::Predicate::Lane { source_word, .. } => {
                    *source_word ^= 1;
                    true
                }
                fc::Predicate::Compare { lhs, rhs, .. }
                | fc::Predicate::And(lhs, rhs)
                | fc::Predicate::Or(lhs, rhs) => alter(lhs) || alter(rhs),
                fc::Predicate::Not(x) => alter(x),
                fc::Predicate::Constant { .. } => false,
            }
        }
        assert!(
            frame
                .contracts
                .iter_mut()
                .filter_map(|c| c.predicate.as_mut())
                .any(alter)
        );
        let mut a = Assembler::new();
        let frame = &plan.formatter.as_ref().unwrap().abi.frames[&formatter.source];
        a.prologue(frame.layout()).unwrap();
        let trap = a.new_label().unwrap();
        let before = a.position();
        assert!(guard_fold_entry(&mut a, &plan, formatter, trap).is_err());
        assert_eq!(a.position(), before);
    }
}

#[cfg(test)]
mod stream_tests {
    use super::*;
    use rable_logic::verify_pure_stream_transition;
    use rable_mir::{RawModuleUnit, pure_stream_transition};
    use rable_semantics::model_linux_elf;
    const SOURCE: &str = r#"
struct State{count:u8,tag:i8,small:i16,medium:i32,wide:i64,mark:u16,top:u64,flag:bool}
struct Report{lo:u64,hi:u64,used:u64}
struct Step{next:State,report:Report,status:u8,stop:bool}
#[verified] #[total] fn stream_init()->State ensures{result.count==0}{return new State{count:0,tag:-128,small:-32768,medium:-2147483648,wide:-9223372036854775808,mark:65535,top:18446744073709551615,flag:true};}
#[verified] #[total] fn stream_step(s:State,lo:u64,hi:u64,used:u64,kind:u8)->Step requires{s.count<=32} requires{used<=16&&kind<=4} ensures{result.next.count<=32}{
    let mut count:u8=s.count;if count<32{count=count+1;}
    let mut next=s; next.count=count;next.flag=!s.flag;
    return new Step{next,report:new Report{lo,hi,used},status:255,stop:kind==0&&used==1&&lo==88};
}
"#;
    fn proof() -> rable_logic::VerifiedStreamTransition {
        let units = vec![RawModuleUnit {
            path: vec![],
            offset: 0,
            file: rable_syntax::parse_project_module(SOURCE).unwrap(),
        }];
        verify_pure_stream_transition(&pure_stream_transition::lower_project(units).unwrap())
            .unwrap()
    }
    /// Guard-only diagnostic. Fixed source words are put directly in their
    /// exact homes to check canonical/contract instructions independently of
    /// external caller transport. No callback body or result-buffer access.
    fn diagnostic(
        plan: &super::super::copy_lower::selected::stream::Plan<'_>,
        id: sc::Identity,
        words: &[u64],
    ) {
        let frame = &plan.abi.frames[&id.source];
        let source = &plan.original.frames[&id.source];
        let mut a = Assembler::new();
        a.prologue(frame.layout()).unwrap();
        let ingress =
            super::super::copy_call_abi::stack_packet::Ingress::from_frame(frame).unwrap();
        assert_eq!(ingress.lanes.len(), words.len());
        for (lane, word) in ingress.lanes.iter().zip(words) {
            a.mov_imm(G::Rax, *word).unwrap();
            a.store(lane.home, G::Rax).unwrap();
        }
        let trap = a.new_label().unwrap();
        let metadata = guard_stream_entry(&mut a, plan, id, trap).unwrap();
        assert_eq!(metadata.identity, id);
        assert_eq!(
            metadata
                .guards
                .iter()
                .filter_map(|g| match g.kind {
                    GuardKind::Requires { index } => Some(index),
                    _ => None,
                })
                .collect::<Vec<_>>(),
            (0..source.guards.len()).collect::<Vec<_>>()
        );
        a.mov_imm(G::Rax, 73).unwrap();
        a.mov_reg(G::Rdx, G::Rax).unwrap();
        a.mov_imm(G::Rax, 0).unwrap();
        a.epilogue().unwrap();
        let trap_at = a.position();
        a.bind(trap).unwrap();
        a.trap().unwrap();
        let bytes = a.finish().unwrap();
        for g in &metadata.guards {
            assert!(
                metadata.start <= g.start
                    && g.start <= g.failure
                    && g.failure + 6 <= g.end
                    && g.end <= metadata.end
            );
            assert_eq!(bytes[g.failure], 0x0f);
            let d = i32::from_le_bytes(bytes[g.failure + 2..g.failure + 6].try_into().unwrap());
            assert_eq!((g.failure + 6) as i64 + i64::from(d), trap_at as i64);
        }
        let image = super::super::scalar_object::model_image(&bytes, &[], 0).unwrap();
        let observed = model_linux_elf(&image, 100_000);
        if source.domain(words).unwrap_or(false) {
            assert_eq!(observed.unwrap().exit_arg, 73);
        } else {
            let why = observed.unwrap_err();
            assert!(why.contains("Ud2"), "unexpected invalid guard path: {why}");
        }
    }
    #[test]
    fn exact_original_stream_nominal_canonical_and_ordered_complete_requires_diagnostic() {
        let proof = proof();
        let plan = super::super::copy_lower::selected::stream::prepare(&proof).unwrap();
        let root = plan.original.roots[1];
        let frame = &plan.original.frames[&root.source];
        assert_eq!(frame.wire_words, 13);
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
        for used in [0, 1, 16, 17] {
            for kind in [0, 1, 2, 3, 4, 255] {
                words[10] = used;
                words[11] = kind;
                diagnostic(&plan, root, &words);
            }
        }
        words[10] = 16;
        words[11] = 0;
        for (index, poison) in [
            (0, 33),
            (1, 128),
            (2, 32768),
            (3, 2147483648),
            (5, 65536),
            (7, 2),
        ] {
            let old = words[index];
            words[index] = poison;
            diagnostic(&plan, root, &words);
            words[index] = old;
        }
        let original = plan
            .original
            .frames
            .values()
            .find(|f| f.source.name == "stream_step")
            .unwrap()
            .identity;
        diagnostic(&plan, original, &words);
        let emitter = super::super::width_emit::Emitter::for_scoped_stream(&plan, root).unwrap();
        assert_eq!(emitter.position(), 0);
        let detached = sc::Identity {
            source: root.source,
            observer: root.observer + 1,
        };
        assert!(super::super::width_emit::Emitter::for_scoped_stream(&plan, detached).is_err());
    }
    #[test]
    fn detached_original_stream_field_path_fails_before_emission() {
        let proof = proof();
        let mut plan = super::super::copy_lower::selected::stream::prepare(&proof).unwrap();
        let root = plan.original.roots[1];
        let frame = plan.original.frames.get_mut(&root.source).unwrap();
        fn alter(p: &mut sc::Predicate) -> bool {
            match p {
                sc::Predicate::Lane { field_path, .. } if !field_path.is_empty() => {
                    field_path[0] ^= 1;
                    true
                }
                sc::Predicate::Compare { lhs, rhs, .. }
                | sc::Predicate::And(lhs, rhs)
                | sc::Predicate::Or(lhs, rhs) => alter(lhs) || alter(rhs),
                sc::Predicate::Not(x) => alter(x),
                _ => false,
            }
        }
        assert!(
            frame
                .guards
                .iter_mut()
                .filter_map(|g| g.predicate.as_mut())
                .any(alter)
        );
        let mut a = Assembler::new();
        a.prologue(plan.abi.frames[&root.source].layout()).unwrap();
        let trap = a.new_label().unwrap();
        let before = a.position();
        assert!(guard_stream_entry(&mut a, &plan, root, trap).is_err());
        assert_eq!(a.position(), before);
    }
}
