//! Body of the checked scalar export. This private empty-Unit leaf leaves RAX
//! unspecified; no pretend integer result or synthetic MIR is introduced.
use super::super::{
    asm::{Assembler, FrameLayout, FunctionId, RelocatableFunction},
    lower::asm_error,
    width_emit::{WidthEmission, emit_selected_width},
    width_validate::validate_selected_body,
    word_width::WordKind,
};
use rable_logic::VerifiedProgram;
use rable_mir::{ExprKind, Function, Terminator, Ty};

#[derive(Debug)]
pub(super) enum Emission {
    Width(WidthEmission),
    EmptyUnit,
}

fn empty_unit(proof: &VerifiedProgram, entry: &str) -> Result<(), String> {
    let source = rable_mir::freestanding_scalar_entry(proof.program(), entry)?;
    let [only] = proof.program().functions.as_slice() else {
        return Err("checked empty Unit does not admit other original declarations".into());
    };
    let [block] = source.blocks.as_slice() else {
        return Err("checked empty Unit needs exactly one original block".into());
    };
    // This first admitted subset has no callees/unrelated graph, hidden work,
    // extra locals or nontrivial contracts. The original selector has already
    // checked all parameter indices, uniqueness, mutability, types and arity.
    if !std::ptr::eq(only, source)
        || source.ret != Ty::Unit
        || source.locals.len() != source.params.len()
        || source.entry != 0
        || proof.block_unreachable(&source.name, 0)
        || source
            .requires
            .iter()
            .chain(&source.ensures)
            .any(|e| e.ty != Ty::Bool || !matches!(e.kind, ExprKind::Bool(true)))
        || !block.statements.is_empty()
        || !block.invariants.is_empty()
        || block.decreases.is_some()
        || !matches!(&block.terminator, Terminator::Return(e) if e.ty == Ty::Unit && matches!(e.kind, ExprKind::Unit))
    {
        return Err("checked Unit outside exact original empty-return subset".into());
    }
    Ok(())
}

pub(super) fn lower(
    proof: &VerifiedProgram,
    entry: &str,
    source: &Function,
    id: usize,
) -> Result<(Emission, RelocatableFunction), String> {
    if !proof
        .program()
        .functions
        .get(id)
        .is_some_and(|f| std::ptr::eq(f, source))
    {
        return Err("checked scalar selected source differs".into());
    }
    if source.ret == Ty::Unit {
        empty_unit(proof, entry)?;
        let mut a = Assembler::new();
        a.prologue(FrameLayout::new(0).map_err(asm_error)?)
            .map_err(asm_error)?;
        // No RAX write: the checked wrapper synthesizes Unit's canonical zero.
        a.epilogue().map_err(asm_error)?;
        let body = a
            .finish_relocatable(FunctionId::new(id))
            .map_err(asm_error)?;
        Ok((Emission::EmptyUnit, body))
    } else {
        let kind = WordKind::from_ty(&source.ret)
            .map_err(|why| format!("checked full scalar type: {why:?}"))?;
        let (emission, body) = emit_selected_width(proof, entry)?;
        if kind != emission.result {
            return Err("checked full scalar original result differs".into());
        }
        Ok((Emission::Width(emission), body))
    }
}
impl Emission {
    pub(super) fn validate(
        &self,
        proof: &VerifiedProgram,
        entry: &str,
        actual: &[u8],
    ) -> Result<(), String> {
        match self {
            Self::Width(e) => validate_selected_body(proof, entry, e, actual),
            Self::EmptyUnit => {
                empty_unit(proof, entry)?;
                // No reads or writes except saving/restoring RBP and RET.
                if actual != [0x55, 0x48, 0x89, 0xe5, 0x48, 0x89, 0xec, 0x5d, 0xc3] {
                    return Err("checked empty Unit body instruction grammar differs".into());
                }
                Ok(())
            }
        }
    }

    pub(super) fn same(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::EmptyUnit, Self::EmptyUnit) => true,
            (Self::Width(a), Self::Width(b)) => {
                a.bytes == b.bytes
                    && a.result == b.result
                    && a.check_sites == b.check_sites
                    && a.guards == b.guards
                    && a.block_offsets == b.block_offsets
                    && a.frame_bytes == b.frame_bytes
                    && a.trap_offset == b.trap_offset
            }
            _ => false,
        }
    }
}
