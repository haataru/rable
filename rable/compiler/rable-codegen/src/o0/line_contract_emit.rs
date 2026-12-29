//! Exact checked scalar line ingress for original verified functions. No
//! original body executes until every full formal and ordered requires pass.
//! Failed internal domain transport traps; checked outer wrapper handles raw
//! external noncanonical values separately. Data only, no host execution.
use super::{
    asm::{Condition as C, Label, Register as G, StackSlot},
    line_callback_plan::{Frame, Predicate, ScalarLine},
    width_abi::WideFrame,
    width_emit::Emitter,
    word_width::{MathValue, Signedness, Width, WordKind},
};
#[cfg(any(test, feature = "own-o0-line-report-model"))]
use super::{
    copy_call_abi::{ReturnKind, WirePosition},
    copy_lower::selected::SelectedBodyPlan,
    line_callback_plan::prepare,
};
use rable_mir::BinOp;
type R<T> = Result<T, String>;
fn err(s: &str) -> String {
    format!("private scalar line ingress: {s}")
}
fn asm<T>(r: Result<T, super::asm::AsmError>) -> R<T> {
    r.map_err(|why| format!("{why:?}"))
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum GuardKind {
    Canonical { position: usize },
    Requires { index: usize },
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Guard {
    pub(super) kind: GuardKind,
    pub(super) start: usize,
    pub(super) end: usize,
    pub(super) failure: usize,
}
#[derive(Debug, Eq, PartialEq)]
pub(super) struct ContractEmission {
    pub(super) function: usize,
    pub(super) start: usize,
    pub(super) end: usize,
    pub(super) guards: Vec<Guard>,
}
pub(super) fn condition(op: BinOp, k: WordKind) -> R<C> {
    let signed = matches!(
        k,
        WordKind::Integer {
            sign: Signedness::Signed,
            ..
        }
    );
    Ok(match (op, signed) {
        (BinOp::Eq, _) => C::Eq,
        (BinOp::Ne, _) => C::Ne,
        (BinOp::Lt, false) => C::Below,
        (BinOp::Le, false) => C::BelowEq,
        (BinOp::Gt, false) => C::Above,
        (BinOp::Ge, false) => C::AboveEq,
        (BinOp::Lt, true) => C::Less,
        (BinOp::Le, true) => C::LessEq,
        (BinOp::Gt, true) => C::Greater,
        (BinOp::Ge, true) => C::GreaterEq,
        _ => return Err(err("unsupported typed compare")),
    })
}
#[derive(Clone, Copy)]
struct GuardFormal {
    local: usize,
    position: usize,
    kind: WordKind,
    received_in: StackSlot,
}
struct GuardHomes {
    parameters: Vec<GuardFormal>,
    scratch: Vec<StackSlot>,
}
impl GuardHomes {
    fn parameters(&self) -> &[GuardFormal] {
        &self.parameters
    }
    fn scratch(&self, index: usize) -> R<StackSlot> {
        self.scratch
            .get(index)
            .copied()
            .ok_or_else(|| err("contract scratch outside exact frame bank"))
    }
}
fn expr(emit: &mut Emitter<'_, '_>, frame: &GuardHomes, p: &Predicate, depth: usize) -> R<()> {
    match p {
        Predicate::Argument { position, kind } => {
            let param = frame
                .parameters()
                .get(*position)
                .ok_or_else(|| err("original formal absent"))?;
            if param.kind != *kind {
                return Err(err("original formal kind differs"));
            }
            asm(emit.a.load(G::Rax, param.received_in))?;
        }
        Predicate::Constant { bits, kind } => {
            if !kind.canonical(*bits) {
                return Err(err("noncanonical original constant"));
            }
            asm(emit.a.mov_imm(G::Rax, *bits))?;
        }
        Predicate::Compare { op, kind, lhs, rhs } => {
            expr(emit, frame, lhs, depth)?;
            asm(emit.a.store(frame.scratch(depth)?, G::Rax))?;
            expr(emit, frame, rhs, depth + 1)?;
            asm(emit.a.mov_reg(G::Rcx, G::Rax))?;
            asm(emit.a.load(G::Rax, frame.scratch(depth)?))?;
            asm(emit.a.cmp(G::Rax, G::Rcx))?;
            asm(emit.a.setcc(G::Rax, condition(*op, *kind)?))?;
        }
        Predicate::And(a, b) | Predicate::Or(a, b) => {
            let done = asm(emit.a.new_label())?;
            expr(emit, frame, a, depth)?;
            asm(emit.a.test(G::Rax, G::Rax))?;
            let c = if matches!(p, Predicate::And(..)) {
                C::Eq
            } else {
                C::Ne
            };
            // Short-circuit: normalized Bool from left remains in RAX.
            asm(emit.a.jcc(c, done))?;
            expr(emit, frame, b, depth)?;
            asm(emit.a.bind(done))?;
        }
        Predicate::Not(a) => {
            expr(emit, frame, a, depth)?;
            asm(emit.a.test(G::Rax, G::Rax))?;
            asm(emit.a.setcc(G::Rax, C::Eq))?;
        }
    }
    Ok(())
}
fn compare_guard(emit: &mut Emitter<'_, '_>, trap: Label, bound: u64, cc: C) -> R<usize> {
    asm(emit.a.mov_imm(G::Rcx, bound))?;
    asm(emit.a.cmp(G::Rax, G::Rcx))?;
    let branch = emit.a.position();
    asm(emit.a.jcc(cc, trap))?;
    Ok(branch)
}
pub(super) fn guard_entry(
    emit: &mut Emitter<'_, '_>,
    line: &ScalarLine<'_>,
    id: usize,
    frame: &WideFrame<'_>,
) -> R<ContractEmission> {
    let source = line.frame(id)?;
    if !std::ptr::eq(source.source, frame.source())
        || source.contracts.len() != source.source.requires.len()
        || frame.scratch_words() < line.scratch_words(id)?
    {
        return Err(err("exact original line source frame differs"));
    }
    let homes = GuardHomes {
        parameters: frame
            .parameters()
            .iter()
            .map(|p| GuardFormal {
                local: p.local,
                position: p.position,
                kind: p.kind,
                received_in: p.received_in,
            })
            .collect(),
        scratch: (0..frame.scratch_words())
            .map(|i| frame.scratch(i))
            .collect::<R<Vec<_>>>()?,
    };
    guard_homes(emit, source, id, &homes)
}
/// Exact selected Copy callback contract adapter. This current shape admits
/// scalar formal words, including a body returning a separate hidden record.
/// Aggregate-formal predicates/guards remain fail-closed; hidden result pointer
/// transport is the distinct ABI obligation, not a source scalar predicate.
#[cfg(any(test, feature = "own-o0-line-report-model"))]
pub(super) fn guard_selected_copy_entry(
    emit: &mut Emitter<'_, '_>,
    plan: &SelectedBodyPlan<'_>,
    id: usize,
) -> R<ContractEmission> {
    let rebound = prepare(plan.selected.source)?;
    if !std::ptr::eq(rebound.ordinary, plan.selected.ordinary)
        || !std::ptr::eq(rebound.ordinary, plan.abi.proof())
        || rebound.selected != plan.selected.selected
        || rebound.selected != plan.abi.entry()
    {
        return Err(err("selected Copy original proof identity differs"));
    }
    let source = rebound
        .frames
        .get(&id)
        .ok_or_else(|| err("selected original contract source absent"))?;
    let retained = plan
        .selected
        .frames
        .get(&id)
        .ok_or_else(|| err("selected retained contract source absent"))?;
    let body = plan
        .bodies
        .get(&id)
        .ok_or_else(|| err("selected original Copy body absent"))?;
    let frame = plan
        .abi
        .frame(id)
        .ok_or_else(|| err("selected original Copy frame absent"))?;
    if !std::ptr::eq(source.source, retained.source)
        || !std::ptr::eq(source.source, body.source)
        || !std::ptr::eq(source.source, frame.source())
        || source.cyclic
        || source.contracts.len() != retained.contracts.len()
        || source
            .contracts
            .iter()
            .zip(&retained.contracts)
            .any(|(a, b)| !std::ptr::eq(a.source, b.source) || a.predicate != b.predicate)
        || frame.parameters().len() != source.source.params.len()
    {
        return Err(err("selected Copy exact contract/frame identity differs"));
    }
    let hidden = usize::from(matches!(frame.result_kind(), ReturnKind::Hidden(_)));
    let mut parameters = vec![];
    for (position, param) in frame.parameters().iter().enumerate() {
        let local = source.source.params[position];
        let decl = &source.source.locals[local];
        let kind = WordKind::from_ty(&decl.ty).map_err(|_| {
            err("aggregate formal ingress guard outside first selected Copy callback")
        })?;
        let [lane] = param.lanes.as_slice() else {
            return Err(err("exact selected scalar formal must occupy one lane"));
        };
        let ordinal = hidden + position;
        if decl.mutable
            || param.formal != local
            || param.shape.ty() != &decl.ty
            || param.shape.lanes() != [kind]
            || param.first_wire != ordinal
            || lane.ordinal != ordinal
            || lane.position != WirePosition::Register(ordinal)
            || lane.kind != kind
            || lane.received_in != frame.local_word(local, 0)?
        {
            return Err(err("selected original scalar formal geometry differs"));
        }
        parameters.push(GuardFormal {
            local,
            position,
            kind,
            received_in: lane.received_in,
        });
    }
    let scratch = (0..body.scalar_words)
        .map(|depth| {
            frame.scratch(
                body.stage_words
                    .checked_add(depth)
                    .ok_or_else(|| err("selected contract scratch offset overflow"))?,
            )
        })
        .collect::<R<Vec<_>>>()?;
    let homes = GuardHomes {
        parameters,
        scratch,
    };
    // Reject aliasing of any contract evaluation slot with a source formal
    // or the complete aggregate stage, even if a future frame is malformed.
    let mut offsets = std::collections::BTreeSet::new();
    for p in &homes.parameters {
        if !offsets.insert(p.received_in.displacement()) {
            return Err(err("selected formal slots alias"));
        }
    }
    for i in 0..body.stage_words {
        if !offsets.insert(frame.scratch(i)?.displacement()) {
            return Err(err("selected aggregate stage aliases formal"));
        }
    }
    for &slot in &homes.scratch {
        if !offsets.insert(slot.displacement()) {
            return Err(err("selected contract scratch aliases stage/formal"));
        }
    }
    guard_homes(emit, source, id, &homes)
}
fn guard_homes(
    emit: &mut Emitter<'_, '_>,
    source: &Frame<'_>,
    id: usize,
    frame: &GuardHomes,
) -> R<ContractEmission> {
    if source.id != id
        || source.contracts.len() != source.source.requires.len()
        || frame.parameters().len() != source.source.params.len()
    {
        return Err(err("original bound contract/home inventory differs"));
    }
    let start = emit.a.position();
    let mut guards = vec![];
    for (position, param) in frame.parameters().iter().enumerate() {
        if source.source.params[position] != param.local || param.position != position {
            return Err(err("exact full formal position differs"));
        }
        if matches!(
            param.kind,
            WordKind::Integer {
                width: Width::W64,
                ..
            }
        ) {
            continue;
        }
        let trap = emit.guard_trap_label()?;
        let start = emit.a.position();
        asm(emit.a.load(G::Rax, param.received_in))?;
        match param.kind {
            WordKind::Bool => {
                let failure = compare_guard(emit, trap, 1, C::Above)?;
                guards.push(Guard {
                    kind: GuardKind::Canonical { position },
                    start,
                    end: emit.a.position(),
                    failure,
                });
            }
            WordKind::Integer { sign, .. } => {
                let (min, max) = param.kind.bounds().map_err(|why| format!("{why:?}"))?;
                if sign == Signedness::Signed {
                    let failure = compare_guard(
                        emit,
                        trap,
                        param
                            .kind
                            .encode(MathValue::Integer(min))
                            .map_err(|why| format!("{why:?}"))?,
                        C::Less,
                    )?;
                    guards.push(Guard {
                        kind: GuardKind::Canonical { position },
                        start,
                        end: emit.a.position(),
                        failure,
                    });
                }
                let start = if sign == Signedness::Signed {
                    emit.a.position()
                } else {
                    start
                };
                let failure = compare_guard(
                    emit,
                    trap,
                    param
                        .kind
                        .encode(MathValue::Integer(max))
                        .map_err(|why| format!("{why:?}"))?,
                    if sign == Signedness::Signed {
                        C::Greater
                    } else {
                        C::Above
                    },
                )?;
                guards.push(Guard {
                    kind: GuardKind::Canonical { position },
                    start,
                    end: emit.a.position(),
                    failure,
                });
            }
        }
    }
    for (index, c) in source.contracts.iter().enumerate() {
        if !std::ptr::eq(c.source, &source.source.requires[index]) {
            return Err(err("original requires identity differs"));
        }
        let p = c
            .predicate
            .as_ref()
            .ok_or_else(|| err("unsupported original requires"))?;
        let trap = emit.guard_trap_label()?;
        let start = emit.a.position();
        expr(emit, frame, p, 0)?;
        asm(emit.a.test(G::Rax, G::Rax))?;
        let failure = emit.a.position();
        asm(emit.a.jcc(C::Eq, trap))?;
        guards.push(Guard {
            kind: GuardKind::Requires { index },
            start,
            end: emit.a.position(),
            failure,
        });
    }
    Ok(ContractEmission {
        function: id,
        start,
        end: emit.a.position(),
        guards,
    })
}
