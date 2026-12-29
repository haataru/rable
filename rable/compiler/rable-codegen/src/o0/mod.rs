//! Private clean-room x86-64 O0 experiment. The default Cranelift route and
//! all existing public profiles remain unchanged. No file/host launch API.
mod abi;
mod asm;
mod backend;
pub(crate) mod byte_stdio_companion;
mod byte_stdio_lower;
mod byte_stdio_model;
mod call_lower;
mod conditional_copy_project;
mod copy_abi;
mod copy_artifact;
mod copy_call_abi;
mod copy_emit;
mod copy_fixed_smoke;
mod copy_lower;
mod copy_validate;
mod direct;
mod direct_abi;
mod direct_smoke;
mod direct_validate;
mod elf;
mod file_fold_callback_plan;
mod file_fold_contract_emit;
mod file_prefix_lower;
mod fixed_smoke;
mod fold_aggregate_emit;
mod freestanding_object;
mod io_abi;
mod line_callback_plan;
mod line_callback_scalar;
mod line_contract_emit;
mod loop_artifact;
mod loop_fixed_smoke;
mod loop_flow;
mod loop_validate;
mod lower;
pub(crate) mod mixed_companion_reloc;
mod mixed_lower;
pub(crate) mod mixed_own_validate;
pub(crate) mod mixed_resource_reloc;
mod object;
mod reloc_object;
mod resource_abi;
mod resource_emit;
mod resource_lower;
pub(crate) mod resource_reloc;
mod scalar_object;
mod scalar_wide_object;
mod selected_companion;
mod selected_copy_callback;
mod selected_copy_emit;
mod stream_callback_plan;
mod stream_combined_manifest;
mod stream_link_plan;
mod stream_model_corpus;
mod stream_model_link;
mod stream_object;
mod stream_report_abi;
mod stream_report_emit;
mod stream_source_trace;
mod stream_stack_watch_plan;
mod validate;
mod verified_link;
mod wide_call_catalog;
mod wide_direct;
mod wide_validate;
mod width;
mod width_abi;
mod width_emit;
mod width_fixed_smoke;
mod width_lower;
mod width_validate;
mod word_width;

use rable_logic::VerifiedProgram;
use rable_mir::{Place, Program, Statement, Terminator, Ty};

const HEADER: usize = 176;
const START_BYTES: usize = 17;
const MAX_TEXT: usize = 1024 * 1024;
const MAX_LOCALS: usize = 256;
const MAX_BLOCKS: usize = 256;
const MAX_STATEMENTS: usize = 4096;

/// The initial O0 contract intentionally excludes every other scalar width
/// and aggregate. Verify first; an admitted MIR is not necessarily supported.
fn scalar(ty: &Ty) -> bool {
    matches!(ty, Ty::U64 | Ty::Bool)
}

fn admit(proof: &VerifiedProgram) -> Result<(), String> {
    let [main] = proof.program().functions.as_slice() else {
        return Err("O0 initial subset requires exactly one function".into());
    };
    if main.name != "main"
        || !main.params.is_empty()
        || !main.total
        || !main.verified
        || !scalar(&main.ret)
        || main.locals.iter().any(|local| !scalar(&local.ty))
        || main.locals.len() > MAX_LOCALS
        || main.blocks.len() > MAX_BLOCKS
        || main.entry >= main.blocks.len()
        || !main
            .requires
            .iter()
            .all(|e| e.ty == Ty::Bool && matches!(e.kind, rable_mir::ExprKind::Bool(true)))
    {
        return Err("O0 initial scalar main/entry contract outside closed subset".into());
    }
    let mut statements = 0usize;
    for (id, block) in main.blocks.iter().enumerate() {
        statements = statements
            .checked_add(block.statements.len())
            .ok_or("O0 statement count overflow")?;
        if statements > MAX_STATEMENTS {
            return Err("O0 statement budget exceeded".into());
        }
        for statement in &block.statements {
            match statement {
                Statement::Call { .. } => return Err("O0 initial subset excludes calls".into()),
                Statement::Assign {
                    place: Place::Local(local),
                    value,
                } if main.locals.get(*local).is_some_and(|l| l.ty == value.ty) => {}
                Statement::Assign { .. } => {
                    return Err("O0 initial subset excludes aggregate or invalid places".into());
                }
                Statement::Check { id: check, .. }
                    if proof.check_proved(&main.name, *check)
                        || proof.block_unreachable(&main.name, id) => {}
                Statement::Check { .. } => {
                    return Err("O0 runtime check not proved in exact MIR".into());
                }
            }
        }
        match &block.terminator {
            Terminator::Goto(to) if *to < main.blocks.len() => {}
            Terminator::Branch {
                condition,
                then_block,
                else_block,
            } if condition.ty == Ty::Bool
                && *then_block < main.blocks.len()
                && *else_block < main.blocks.len() => {}
            Terminator::Return(e) if e.ty == main.ret => {}
            Terminator::Unreachable if proof.block_unreachable(&main.name, id) => {}
            _ => return Err("O0 unsupported or invalid terminator".into()),
        }
    }
    Ok(())
}

/// Bytes from the private lowering/assembler, not an accepted executable.
/// The initial source subset has exactly one entry at the beginning of text.
#[derive(Debug)]
pub(super) struct Text {
    bytes: Vec<u8>,
    entry_offset: usize,
}
impl Text {
    pub(super) fn new(bytes: Vec<u8>, entry_offset: usize) -> Result<Self, String> {
        if bytes.is_empty() || bytes.len() > MAX_TEXT || entry_offset != 0 {
            return Err("O0 emitted text extent or entry outside closed subset".into());
        }
        Ok(Self {
            bytes,
            entry_offset,
        })
    }
}

/// Bind the exact Linux startup to the own-emitted main, with no external
/// assembler or linker. All source-body displacements are text-relative.
fn payload(text: &Text) -> Result<Vec<u8>, String> {
    if text.bytes.is_empty() || text.bytes.len() > MAX_TEXT || text.entry_offset != 0 {
        return Err("O0 ELF text outside initial subset".into());
    }
    let call_offset = START_BYTES
        .checked_add(text.entry_offset)
        .and_then(|target| target.checked_sub(5))
        .and_then(|delta| i32::try_from(delta).ok())
        .ok_or("O0 startup call rel32 overflow")?;
    let mut bytes = vec![0xe8];
    bytes.extend(call_offset.to_le_bytes());
    bytes.extend([
        0x48, 0x89, 0xc7, 0xb8, 0x3c, 0, 0, 0, 0x0f, 0x05, 0x0f, 0x0b,
    ]);
    if bytes.len() != START_BYTES {
        return Err("O0 unexpected startup length".into());
    }
    bytes.extend_from_slice(&text.bytes);
    Ok(bytes)
}

/// Delegate only to the independently implemented clean-room byte packer.
fn image(text: &Text) -> Result<Vec<u8>, String> {
    elf::encode(&payload(text)?, 0)
}

/// Private immutable data candidate bound to the exact retained verified MIR.
/// Its construction cannot accept a caller-supplied MIR graph, ELF, file path
/// or substitute externally generated code. No method installs or runs it.
#[derive(Debug)]
pub(super) struct Artifact {
    program: Program,
    text: Text,
    bytes: Vec<u8>,
}
impl Artifact {
    pub(super) fn bytes(&self) -> &[u8] {
        &self.bytes
    }
    pub(super) fn program(&self) -> &Program {
        &self.program
    }
    pub(super) fn text_entry_offset(&self) -> usize {
        self.text.entry_offset
    }
    pub(super) fn check_binding(&self, proof: &VerifiedProgram) -> Result<(), String> {
        admit(proof)?;
        if self.program != *proof.program() || self.bytes != image(&self.text)? {
            return Err("O0 candidate differs from retained MIR or exact ELF envelope".into());
        }
        elf::validate(&self.bytes, &payload(&self.text)?, 0)
    }
}

pub(super) fn build_candidate(proof: &VerifiedProgram) -> Result<Artifact, String> {
    admit(proof)?;
    let text = lower::lower(proof)?;
    let artifact = Artifact {
        program: proof.program().clone(),
        bytes: image(&text)?,
        text,
    };
    artifact.check_binding(proof)?;
    Ok(artifact)
}

/// Even an independently matched finite observation is data only. This token
/// neither grants host execution authority nor certifies the general backend.
struct ValidatedArtifact(Artifact);
impl ValidatedArtifact {
    fn bytes(&self) -> &[u8] {
        self.0.bytes()
    }
}
fn build_validated(proof: &VerifiedProgram) -> Result<ValidatedArtifact, String> {
    let candidate = build_candidate(proof)?;
    validate::validate(proof, &candidate)?;
    candidate.check_binding(proof)?;
    Ok(ValidatedArtifact(candidate))
}

#[test]
fn o0_closed_elf_envelope_checks_no_launch() {
    let text = Text::new(vec![0xc3], 0).unwrap();
    let bytes = image(&text).unwrap();
    assert_eq!(bytes.len(), HEADER + START_BYTES + 1);
    assert_eq!(&bytes[HEADER..HEADER + 5], &[0xe8, 12, 0, 0, 0]);
    assert_eq!(&bytes[HEADER + START_BYTES..], &[0xc3]);
    assert!(Text::new(vec![], 0).is_err());
    assert!(Text::new(vec![0xc3], 1).is_err());
    assert!(Text::new(vec![0; MAX_TEXT + 1], 0).is_err());
}

#[test]
fn o0_exact_source_binding_and_matched_literal_data_no_launch() {
    fn verified(literal: u64) -> VerifiedProgram {
        let source = format!(
            "#[verified] #[total] fn main()->u64 ensures{{result=={literal}}}{{return {literal};}}"
        );
        let ast = rable_syntax::parse(&source).unwrap();
        let program = rable_mir::lower(&ast).unwrap();
        rable_logic::verify(&program).verified.unwrap()
    }
    let proof = verified(42);
    let other = verified(43);
    let mut candidate = build_candidate(&proof).unwrap();
    assert_eq!(candidate.program(), proof.program());
    assert_eq!(candidate.text_entry_offset(), 0);
    assert!(candidate.check_binding(&other).is_err());
    candidate.bytes[HEADER] ^= 1;
    assert!(candidate.check_binding(&proof).is_err());
    let observed = build_validated(&proof).unwrap();
    assert_eq!(observed.bytes(), build_candidate(&proof).unwrap().bytes());
}
