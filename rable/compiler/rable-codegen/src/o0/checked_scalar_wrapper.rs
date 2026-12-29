//! Exact canonical checked wrapper shared by original selected scalar callbacks.
use super::asm::{Assembler, Condition, FrameLayout, FunctionId, Register, RelocatableFunction};
use super::lower::asm_error;
use super::object::SCALAR_WRAPPER_ID;
use super::word_width::{Signedness, Width, WordKind};
use rable_mir::Ty;
type R<T> = Result<T, String>;
fn err(why: &str) -> String {
    format!("private O0 selected companion: {why}")
}
const A: Register = Register::Rax;
const C: Register = Register::Rcx;
const D: Register = Register::Rdx;
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Formal {
    pub(super) position: usize,
    pub(super) source_local: usize,
    pub(super) kind: WordKind,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct IngressGuard {
    pub(super) position: usize,
    pub(super) start: usize,
    pub(super) branch_offset: usize,
}
// Resource-to-pure ABI deliberately remains the existing u8/u64/Bool
// boundary. The original pure closure may use all eight widths internally.
pub(super) fn mixed_kind(ty: &Ty) -> R<WordKind> {
    match ty {
        Ty::U8 | Ty::U64 | Ty::Bool => {
            WordKind::from_ty(ty).map_err(|why| err(&format!("mixed word type: {why:?}")))
        }
        _ => Err(err("unsupported mixed boundary word type")),
    }
}

pub(super) fn wrapper_inner(
    selected: usize,
    formals: &[Formal],
    max_arity: usize,
) -> R<(RelocatableFunction, Vec<IngressGuard>, usize)> {
    if selected >= SCALAR_WRAPPER_ID || formals.len() > max_arity {
        return Err(err(
            "wrapper source ID or register arity outside exact mixed ABI",
        ));
    }
    let frame = FrameLayout::new(formals.len()).map_err(asm_error)?;
    let mut a = Assembler::new();
    a.prologue(frame).map_err(asm_error)?;
    let mut homes = std::collections::BTreeSet::new();
    for (i, formal) in formals.iter().enumerate() {
        if i != formal.position || !homes.insert(formal.source_local) {
            return Err(err("wrapper argument source order differs"));
        }
        let register = Register::sysv_argument(i).map_err(asm_error)?;
        a.store(frame.slot(i).map_err(asm_error)?, register)
            .map_err(asm_error)?;
    }
    let invalid = a.new_label().map_err(asm_error)?;
    let mut guards = Vec::new();
    for formal in formals {
        let max = match formal.kind {
            WordKind::Bool => 1,
            WordKind::Integer {
                width: Width::W8,
                sign: Signedness::Unsigned,
            } => 255,
            WordKind::Integer {
                width: Width::W64,
                sign: Signedness::Unsigned,
            } => continue,
            _ => return Err(err("mixed ingress type differs")),
        };
        let start = a.position();
        a.load(A, frame.slot(formal.position).map_err(asm_error)?)
            .map_err(asm_error)?;
        a.mov_imm(C, max).map_err(asm_error)?;
        a.cmp(A, C).map_err(asm_error)?;
        let branch_offset = a.position();
        a.jcc(Condition::Above, invalid).map_err(asm_error)?;
        guards.push(IngressGuard {
            position: formal.position,
            start,
            branch_offset,
        });
    }
    for formal in formals {
        a.load(
            Register::sysv_argument(formal.position).map_err(asm_error)?,
            frame.slot(formal.position).map_err(asm_error)?,
        )
        .map_err(asm_error)?;
    }
    let call = a.call_local(FunctionId::new(selected)).map_err(asm_error)?;
    // Exact successful status/value pair; canonical result comes from
    // proof-bound ordinary body, never truncation of the returned word.
    a.mov_reg(D, A).map_err(asm_error)?;
    a.mov_imm(A, 0).map_err(asm_error)?;
    a.epilogue().map_err(asm_error)?;
    let invalid_offset = a.position();
    a.bind(invalid).map_err(asm_error)?;
    a.mov_imm(A, 0).map_err(asm_error)?;
    a.mov_reg(D, A).map_err(asm_error)?;
    a.mov_imm(A, 1).map_err(asm_error)?;
    a.epilogue().map_err(asm_error)?;
    let result = a
        .finish_relocatable(FunctionId::new(SCALAR_WRAPPER_ID))
        .map_err(asm_error)?;
    if result.call_sites() != [call]
        || result.bytes().get(call.opcode_offset..call.return_offset) != Some(&[0xe8, 0, 0, 0, 0])
        || call.return_offset != call.opcode_offset + 5
    {
        return Err(err("wrapper original E8 placeholder mismatch"));
    }
    Ok((result, guards, invalid_offset))
}

/// Original sealed parameterized line callback only. Resource mixed wrapper
/// retains its two-register constraint; wider public admission unchanged.
pub(super) fn line_scalar_wrapper(
    line: &super::line_callback_plan::ScalarLine<'_>,
) -> R<(RelocatableFunction, Vec<IngressGuard>, usize)> {
    let plan = line.plan();
    let f = line.frame(plan.selected)?.source;
    if !std::ptr::eq(f, &plan.ordinary.program().functions[plan.selected])
        || f.name != "main"
        || !f.requires.is_empty()
        || f.ret != Ty::U64
        || !(5..=6).contains(&f.params.len())
    {
        return Err(err("exact normalized line callback entry differs"));
    }
    let formals = f
        .params
        .iter()
        .enumerate()
        .map(|(position, &local)| {
            Ok(Formal {
                position,
                source_local: local,
                kind: mixed_kind(&f.locals[local].ty)?,
            })
        })
        .collect::<R<Vec<_>>>()?;
    wrapper_inner(plan.selected, &formals, 6)
}

/// Exact original selected Copy closure's scalar external entry. Internal
/// aggregate sret transport is not exposed as an external pointer ABI.
#[cfg(any(test, feature = "own-o0-line-report-model"))]
pub(super) fn selected_copy_wrapper(
    plan: &super::copy_lower::selected::SelectedBodyPlan<'_>,
) -> R<(RelocatableFunction, Vec<IngressGuard>, usize)> {
    let source = &plan.selected;
    let f = source.frames[&source.selected].source;
    if !matches!(source.source, super::line_callback_plan::Source::Report(_))
        || !std::ptr::eq(plan.abi.proof(), source.ordinary)
        || !std::ptr::eq(f, &source.ordinary.program().functions[source.selected])
        || f.name != "main"
        || !f.requires.is_empty()
        || f.ret != Ty::U64
        || f.params.len() != 6
        || plan.abi.entry() != source.selected
    {
        return Err(err("selected Copy original report wrapper entry differs"));
    }
    let formals = f
        .params
        .iter()
        .enumerate()
        .map(|(position, &local)| {
            Ok(Formal {
                position,
                source_local: local,
                kind: mixed_kind(&f.locals[local].ty)?,
            })
        })
        .collect::<R<Vec<_>>>()?;
    wrapper_inner(source.selected, &formals, 6)
}
