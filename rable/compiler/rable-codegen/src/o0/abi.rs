//! Private O0 System V AMD64 word ABI and source-attached frame roles.
//!
//! The first code emitter accepts only one parameterless verified total
//! scalar main with literal-true preconditions. A scalar word is an exact
//! zero-extended u64, or a canonical boolean 0/1 in all 64 bits. Narrow u8
//! representation is reserved in signature metadata, not admitted by the
//! initial closed frame. There is no pointer, stack argument, sret, variadic,
//! foreign, resource, or direct-call admission.
//!
//! On ordinary entry the return address is at [rsp], rsp % 16 == 8.
//! push rbp; mov rbp,rsp sets an aligned base, and the explicit frame is a
//! multiple of 16. The saved RBP and return word are at [rbp] and [rbp+8].
//! Every role slot lies strictly below RBP, with only nonnegative padding
//! at the bottom of the reserved extent. Initial lowering uses RAX/RCX,
//! neither callee-saved. It may not borrow RBX or R12..R15; RBP restores
//! exactly via the normal frame epilogue. This is ABI geometry, not proof
//! that particular machine instructions preserve it.
use super::asm::{FrameLayout, StackSlot};
use rable_mir::{ExprKind, Function, Ty};

const WORD_BYTES: usize = 8;
const STACK_ALIGNMENT: usize = 16;
const REGISTER_ARGUMENT_LIMIT: usize = 6;
const MAX_SLOTS: usize = 256;

fn error(message: &str) -> String {
    format!("private scalar O0 ABI: {message}")
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum ScalarWord {
    U64,
    Bool,
    // Representation reserved for later explicit narrow scalar admission.
    U8,
}
impl ScalarWord {
    pub(super) fn from_ty(ty: &Ty) -> Result<Self, String> {
        match ty {
            Ty::U64 => Ok(Self::U64),
            Ty::Bool => Ok(Self::Bool),
            Ty::U8 => Ok(Self::U8),
            _ => Err(error("type outside scalar word metadata")),
        }
    }

    #[cfg(test)]
    pub(super) fn canonical(self, word: u64) -> bool {
        match self {
            Self::U64 => true,
            Self::Bool => word <= 1,
            Self::U8 => word <= u64::from(u8::MAX),
        }
    }

    fn initial(self) -> bool {
        matches!(self, Self::U64 | Self::Bool)
    }
}

/// Future ABI metadata only. Ordered parameter positions 0..5 denote the
/// platform's RDI, RSI, RDX, RCX, R8, R9 word transports; they do not
/// introduce machine register definitions or authorize generation of a call.
/// The source parameter local ID is retained independently of its position.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct ParameterWord {
    local: usize,
    word: ScalarWord,
}
impl ParameterWord {
    #[cfg(test)]
    pub(super) fn local(self) -> usize {
        self.local
    }

    #[cfg(test)]
    pub(super) fn word(self) -> ScalarWord {
        self.word
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct SignatureMetadata {
    params: Vec<ParameterWord>,
    result: ScalarWord,
}
impl SignatureMetadata {
    pub(super) fn from_function(function: &Function) -> Result<Self, String> {
        if function.params.len() > REGISTER_ARGUMENT_LIMIT {
            return Err(error("stack arguments outside reserved metadata"));
        }
        let mut params = Vec::new();
        for &id in &function.params {
            let local = function
                .locals
                .get(id)
                .ok_or_else(|| error("parameter local absent"))?;
            if local.mutable || params.iter().any(|p: &ParameterWord| p.local == id) {
                return Err(error("mutable or duplicate parameter local"));
            }
            params.push(ParameterWord {
                local: id,
                word: ScalarWord::from_ty(&local.ty)?,
            });
        }
        Ok(Self {
            params,
            result: ScalarWord::from_ty(&function.ret)?,
        })
    }

    pub(super) fn parameters(&self) -> &[ParameterWord] {
        &self.params
    }

    pub(super) fn result(&self) -> ScalarWord {
        self.result
    }
}

/// The ABI owns the source-role allocation. The assembler owns the only
/// machine stack-slot type and displacement encoding. This plan checks that
/// its geometry is exactly what the initial ABI claims rather than defining
/// a parallel stack representation. No raw displacement is accepted from a
/// caller.
#[derive(Debug)]
pub(super) struct ClosedFrame {
    layout: FrameLayout,
    locals: Vec<ScalarWord>,
    scratch_words: usize,
    result: ScalarWord,
}
impl ClosedFrame {
    pub(super) fn new(function: &Function, scratch_words: usize) -> Result<Self, String> {
        if function.name != "main" {
            return Err(error("function outside initial closed entry ABI"));
        }
        Self::new_selected(function, scratch_words)
    }

    /// Same closed scalar frame geometry for an original freestanding
    /// selection. The caller must enforce the selected-entry proof policy;
    /// this helper never manufactures source identity or proof evidence.
    pub(super) fn new_selected(function: &Function, scratch_words: usize) -> Result<Self, String> {
        let sig = SignatureMetadata::from_function(function)?;
        if !sig.parameters().is_empty()
            || !sig.result().initial()
            || !function.verified
            || !function.total
            || function.blocks.is_empty()
            || function.entry >= function.blocks.len()
            || function
                .requires
                .iter()
                .any(|p| p.ty != Ty::Bool || p.kind != ExprKind::Bool(true))
        {
            return Err(error("function outside initial closed entry ABI"));
        }
        let locals = function
            .locals
            .iter()
            .map(|local| {
                let kind = ScalarWord::from_ty(&local.ty)?;
                if !kind.initial() {
                    return Err(error("local outside initial scalar ABI"));
                }
                Ok(kind)
            })
            .collect::<Result<Vec<_>, _>>()?;
        let slots = locals
            .len()
            .checked_add(scratch_words)
            .filter(|&count| count <= MAX_SLOTS)
            .ok_or_else(|| error("combined source and scratch slot budget exceeded"))?;
        let layout =
            FrameLayout::new(slots).map_err(|why| format!("O0 assembler frame: {why:?}"))?;
        // Cross-check assembler layout against independent ABI arithmetic.
        // In particular no local can alias saved RBP, return address, or a
        // scratch/padding word; an empty frame has no phantom local role.
        let bytes = slots
            .checked_mul(WORD_BYTES)
            .ok_or_else(|| error("frame size overflow"))?;
        let reserved = bytes
            .checked_add(STACK_ALIGNMENT - 1)
            .map(|n| n & !(STACK_ALIGNMENT - 1))
            .ok_or_else(|| error("stack alignment overflow"))?;
        if layout.slot_count() != slots || usize::try_from(layout.frame_bytes()) != Ok(reserved) {
            return Err(error("assembler frame extent differs from ABI"));
        }
        for i in 0..slots {
            let expected = -i32::try_from((i + 1) * WORD_BYTES)
                .map_err(|_| error("slot displacement outside i32"))?;
            let actual = layout
                .slot(i)
                .map_err(|why| format!("O0 assembler slot: {why:?}"))?;
            if actual.displacement() != expected
                || expected >= 0
                || expected.unsigned_abs() > layout.frame_bytes()
            {
                return Err(error("assembler displacement differs from ABI role"));
            }
        }
        Ok(Self {
            layout,
            locals,
            scratch_words,
            result: sig.result(),
        })
    }

    pub(super) fn layout(&self) -> FrameLayout {
        self.layout
    }

    pub(super) fn local_count(&self) -> usize {
        self.locals.len()
    }

    pub(super) fn scratch_words(&self) -> usize {
        self.scratch_words
    }

    pub(super) fn local_word(&self, local: usize) -> Result<ScalarWord, String> {
        self.locals
            .get(local)
            .copied()
            .ok_or_else(|| error("local role not in exact source layout"))
    }

    pub(super) fn local_slot(&self, local: usize) -> Result<StackSlot, String> {
        self.local_word(local)?;
        self.layout
            .slot(local)
            .map_err(|why| format!("O0 assembler local: {why:?}"))
    }

    pub(super) fn scratch_slot(&self, index: usize) -> Result<StackSlot, String> {
        if index >= self.scratch_words {
            return Err(error("scratch role not in exact source layout"));
        }
        self.layout
            .slot(self.locals.len() + index)
            .map_err(|why| format!("O0 assembler scratch: {why:?}"))
    }

    pub(super) fn result(&self) -> ScalarWord {
        self.result
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_mir::{BasicBlock, Expr, Local, Terminator};

    fn function(types: &[Ty]) -> Function {
        Function {
            name: "main".into(),
            locals: types
                .iter()
                .enumerate()
                .map(|(i, ty)| Local {
                    name: format!("v{i}"),
                    ty: ty.clone(),
                    mutable: false,
                })
                .collect(),
            params: Vec::new(),
            ret: Ty::U64,
            entry: 0,
            blocks: vec![BasicBlock {
                statements: Vec::new(),
                terminator: Terminator::Return(Expr {
                    ty: Ty::U64,
                    kind: ExprKind::Int(42),
                }),
                invariants: Vec::new(),
                decreases: None,
            }],
            requires: Vec::new(),
            ensures: Vec::new(),
            total: true,
            verified: true,
        }
    }

    #[test]
    fn exact_word_roles_frame_alignment_and_padding() {
        let empty = ClosedFrame::new(&function(&[]), 0).unwrap();
        assert_eq!(empty.layout().frame_bytes(), 0);
        assert!(empty.local_slot(0).is_err());
        assert!(empty.scratch_slot(0).is_err());
        for (locals, scratch) in [(0, 1), (1, 0), (1, 1), (2, 1), (3, 5), (128, 128)] {
            let f = function(&vec![Ty::U64; locals]);
            let frame = ClosedFrame::new(&f, scratch).unwrap();
            assert_eq!(frame.local_count(), locals);
            assert_eq!(frame.scratch_words(), scratch);
            assert_eq!(
                frame.layout().frame_bytes(),
                ((locals + scratch).div_ceil(2) * 16) as u32
            );
            let mut displacements = Vec::new();
            for id in 0..locals {
                assert_eq!(frame.local_word(id).unwrap(), ScalarWord::U64);
                displacements.push(frame.local_slot(id).unwrap().displacement());
            }
            for id in 0..scratch {
                displacements.push(frame.scratch_slot(id).unwrap().displacement());
            }
            // Independent enumeration from the ABI's saved RBP address.
            assert_eq!(
                displacements,
                (1..=locals + scratch)
                    .map(|i| -(8 * i as i32))
                    .collect::<Vec<_>>()
            );
            assert!(frame.local_slot(locals).is_err());
            assert!(frame.scratch_slot(scratch).is_err());
        }
        assert!(ClosedFrame::new(&function(&vec![Ty::U64; 256]), 1).is_err());
        assert!(ClosedFrame::new(&function(&[Ty::U64]), usize::MAX).is_err());
    }

    #[test]
    fn narrow_metadata_is_not_closed_entry_admission() {
        let mut f = function(&[Ty::Bool, Ty::U64]);
        f.ret = Ty::Bool;
        let frame = ClosedFrame::new(&f, 1).unwrap();
        assert_eq!(frame.result(), ScalarWord::Bool);
        assert_eq!(frame.local_word(0).unwrap(), ScalarWord::Bool);
        assert_eq!(frame.local_word(1).unwrap(), ScalarWord::U64);
        assert_eq!(frame.local_slot(0).unwrap().displacement(), -8);
        assert!(ScalarWord::Bool.canonical(1));
        assert!(!ScalarWord::Bool.canonical(2));
        assert!(ScalarWord::U64.canonical(u64::MAX));
        assert!(ScalarWord::U8.canonical(255));
        assert!(!ScalarWord::U8.canonical(256));
        let narrow = function(&[Ty::U8]);
        assert!(SignatureMetadata::from_function(&narrow).is_ok());
        assert!(ClosedFrame::new(&narrow, 0).is_err());
        f.ret = Ty::U8;
        assert!(ClosedFrame::new(&f, 0).is_err());
        f.ret = Ty::Bool;
        f.requires.push(Expr {
            ty: Ty::Bool,
            kind: ExprKind::Bool(false),
        });
        assert!(ClosedFrame::new(&f, 0).is_err());
        f.requires.clear();
        f.total = false;
        assert!(ClosedFrame::new(&f, 0).is_err());
        f.total = true;
        f.verified = false;
        assert!(ClosedFrame::new(&f, 0).is_err());
    }

    #[test]
    fn future_register_metadata_retains_order_and_has_no_closed_call_gate() {
        let mut f = function(&[
            Ty::U64,
            Ty::U8,
            Ty::Bool,
            Ty::U64,
            Ty::Bool,
            Ty::U64,
            Ty::U64,
        ]);
        f.params = vec![2, 0, 5, 1, 3, 4];
        let sig = SignatureMetadata::from_function(&f).unwrap();
        let observed = sig
            .parameters()
            .iter()
            .copied()
            .map(|p| (p.local(), p.word()))
            .collect::<Vec<_>>();
        assert_eq!(
            observed,
            [
                (2, ScalarWord::Bool),
                (0, ScalarWord::U64),
                (5, ScalarWord::U64),
                (1, ScalarWord::U8),
                (3, ScalarWord::U64),
                (4, ScalarWord::Bool),
            ]
        );
        assert!(ClosedFrame::new(&f, 0).is_err());
        f.params.push(6);
        assert!(SignatureMetadata::from_function(&f).is_err());
        f.params = vec![0, 0];
        assert!(SignatureMetadata::from_function(&f).is_err());
        f.params = vec![0, 99];
        assert!(SignatureMetadata::from_function(&f).is_err());
        f.params = vec![1];
        f.locals[1].mutable = true;
        assert!(SignatureMetadata::from_function(&f).is_err());
        f.locals[1].mutable = false;
        f.locals[1].ty = Ty::Array(Box::new(Ty::U64), 1);
        assert!(SignatureMetadata::from_function(&f).is_err());
    }
}
