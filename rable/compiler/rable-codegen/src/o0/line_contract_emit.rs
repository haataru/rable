//! Exact checked scalar line ingress for original verified functions. No
//! original body executes until every full formal and ordered requires pass.
//! Failed internal domain transport traps; checked outer wrapper handles raw
//! external noncanonical values separately. Data only, no host execution.
use super::{
    asm::{Condition as C, Label, Register as G},
    line_callback_plan::{Predicate, ScalarLine},
    width_abi::WideFrame,
    width_emit::Emitter,
    word_width::{MathValue, Signedness, Width, WordKind},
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
fn condition(op: BinOp, k: WordKind) -> R<C> {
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
fn expr(emit: &mut Emitter<'_, '_>, frame: &WideFrame<'_>, p: &Predicate, depth: usize) -> R<()> {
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
