//! Private clean-room x86-64 O0 experiment. The default Cranelift route and
//! all existing public profiles remain unchanged. Explicit sealed ordinary
//! publication is separate from model construction; no host launch API.
mod abi;
mod advanced_artifact;
mod asm;
#[cfg(test)]
mod backend;
#[cfg(test)]
pub(crate) mod byte_stdio_companion;
#[cfg(test)]
mod byte_stdio_lower;
#[cfg(test)]
mod byte_stdio_model;
mod call_lower;
#[cfg(any(test, feature = "own-o0-line-report-model"))]
mod checked_copy_companion;
#[cfg(any(test, feature = "own-o0-line-model"))]
mod checked_scalar_wrapper;
#[cfg(any(test, feature = "own-o0-stream-report-model"))]
mod conditional_copy_project;
#[cfg(any(test, feature = "own-o0-experimental"))]
mod copy_abi;
#[cfg(any(test, feature = "own-o0-experimental"))]
mod copy_artifact;
#[cfg(any(test, feature = "own-o0-experimental"))]
mod copy_call_abi;
#[cfg(any(test, feature = "own-o0-experimental"))]
mod copy_contract_evidence;
#[cfg(any(test, feature = "own-o0-experimental"))]
mod copy_emit;
#[cfg(test)]
mod copy_fixed_smoke;
#[cfg(any(test, feature = "own-o0-experimental"))]
mod copy_lower;
#[cfg(any(test, feature = "own-o0-experimental"))]
mod copy_nominal_words;
#[cfg(any(test, feature = "own-o0-experimental"))]
mod copy_source_facts;
#[cfg(any(test, feature = "own-o0-experimental"))]
mod copy_validate;
mod direct;
mod direct_abi;
#[cfg(test)]
mod direct_smoke;
mod direct_validate;
#[cfg(test)]
mod dynamic_copy_fixed_smoke;
#[cfg(feature = "own-o0-dynamic-fixed-shared-model")]
pub(super) mod dynamic_fixed_shared_array;
mod elf;
#[cfg(feature = "own-o0-experimental")]
pub(super) mod experimental;
#[cfg(feature = "own-o0-effects-experimental")]
pub(super) mod experimental_effect;
#[cfg(feature = "own-o0-effects-experimental")]
pub(super) mod experimental_heap;
#[cfg(feature = "own-o0-experimental")]
pub(super) mod experimental_object;
#[cfg(feature = "own-o0-experimental")]
pub(super) mod experimental_publish;
#[cfg(feature = "own-o0-experimental")]
pub(super) mod experimental_replay;
#[cfg(feature = "own-o0-effects-experimental")]
pub(super) mod experimental_scoped;
#[cfg(any(test, feature = "own-o0-file-fold-model"))]
mod file_fold_abi;
#[cfg(any(test, feature = "own-o0-file-fold-model"))]
mod file_fold_callback_plan;
#[cfg(any(test, feature = "own-o0-stream-report-model"))]
mod file_fold_contract_emit;
#[cfg(any(test, feature = "own-o0-file-fold-model"))]
mod file_fold_emit;
#[cfg(any(test, feature = "own-o0-file-fold-model"))]
mod file_fold_link_plan;
#[cfg(any(test, feature = "own-o0-file-fold-model"))]
pub(crate) mod file_fold_linked;
#[cfg(any(test, feature = "own-o0-file-fold-model"))]
mod file_fold_observer_adapter;
#[cfg(any(test, feature = "own-o0-file-fold-model"))]
mod file_fold_source_trace;
#[cfg(test)]
mod file_fold_stack_watch_plan;
#[cfg(any(test, feature = "own-o0-prefix-model"))]
pub(crate) mod file_prefix_companion;
#[cfg(any(test, feature = "own-o0-prefix-model"))]
mod file_prefix_emit;
#[cfg(any(test, feature = "own-o0-prefix-model"))]
mod file_prefix_lower;
#[cfg(any(test, feature = "own-o0-prefix-model"))]
pub(crate) mod file_prefix_reloc;
#[cfg(test)]
mod fixed_exclusive_array;
#[cfg(any(
    feature = "own-o0-typed-vector-model",
    feature = "own-o0-scalar-stream-model",
    feature = "own-o0-file-buffer-model",
    feature = "own-o0-typed-heap-map-model",
    feature = "own-o0-legacy-map-model",
    feature = "own-o0-typed-heap-set-model",
    feature = "own-o0-prefix-model"
))]
mod fixed_runtime_image;
#[cfg(any(test, feature = "own-o0-experimental"))]
mod fixed_shared_array;

#[cfg(test)]
mod fixed_smoke;
#[cfg(any(test, feature = "own-o0-stream-report-model"))]
mod fold_aggregate_emit;
mod freestanding_object;
#[cfg(any(test, feature = "own-o0-experimental"))]
mod freestanding_wide_direct_object;
mod freestanding_width_unit_object;
#[cfg(any(test, feature = "own-o0-effects-experimental"))]
mod heap_associative_emit;
#[cfg(any(test, feature = "own-o0-effects-experimental"))]
mod heap_associative_lower;
#[cfg(any(test, feature = "own-o0-effects-experimental"))]
mod heap_associative_reloc;
#[cfg(any(test, feature = "own-o0-typed-heap-set-model"))]
mod heap_associative_validate;
#[cfg(any(test, feature = "own-o0-bulk-stream-linked"))]
pub(super) mod implicit_bulk_stream_link;
#[cfg(any(test, feature = "own-o0-bulk-stream-object"))]
mod implicit_bulk_stream_loop;
#[cfg(feature = "own-o0-bulk-stream-object")]
pub(super) mod implicit_bulk_stream_object;
#[cfg(any(test, feature = "own-o0-bulk-stream-object"))]
mod implicit_bulk_stream_reloc;
#[cfg(any(
    test,
    feature = "own-o0-scalar-stream-model",
    feature = "own-o0-file-buffer-model"
))]
mod implicit_byte_owner;
#[cfg(any(test, feature = "own-o0-original-byte-model"))]
mod implicit_byte_owner_reloc;
#[cfg(test)]
mod implicit_byte_owner_source_effects;
#[cfg(any(test, feature = "own-o0-original-byte-model"))]
mod implicit_byte_owner_threshold;
#[cfg(any(test, feature = "own-o0-original-byte-model"))]
pub(crate) mod implicit_byte_owner_threshold_link;
#[cfg(feature = "own-o0-original-file-combined-model")]
mod implicit_file_mode101_runtime_binding;
#[cfg(any(test, feature = "own-o0-file-buffer-model"))]
mod implicit_file_owner;
#[cfg(any(test, feature = "own-o0-file-buffer-model"))]
mod implicit_file_owner_reloc;
#[cfg(test)]
mod implicit_file_owner_threshold;
#[cfg(any(test, feature = "own-o0-file-buffer-model"))]
pub(super) mod implicit_file_owner_threshold_link;
#[cfg(any(feature = "own-o0-file-buffer-model", feature = "own-o0-prefix-model"))]
pub(crate) mod implicit_file_runtime_binding;
#[cfg(any(
    test,
    feature = "own-o0-scalar-stream-model",
    feature = "own-o0-file-buffer-model"
))]
mod implicit_microstep_catalog;
#[cfg(any(test, feature = "own-o0-scalar-stream-model"))]
mod implicit_stream_loop;
#[cfg(any(test, feature = "own-o0-scalar-stream-model"))]
pub(super) mod implicit_stream_loop_link;
#[cfg(any(test, feature = "own-o0-scalar-stream-model"))]
mod implicit_stream_loop_reloc;
#[cfg(any(test, feature = "own-o0-prefix-model", feature = "own-o0-line-model"))]
mod io_abi;
#[cfg(feature = "own-o0-legacy-map-model")]
pub(super) mod legacy_heap_map_model;
#[cfg(feature = "own-o0-legacy-map-model")]
mod legacy_heap_map_runtime_binding;
#[cfg(all(test, feature = "own-o0-legacy-map-model"))]
mod legacy_heap_map_runtime_metadata;
#[cfg(any(test, feature = "own-o0-line-model"))]
mod line_callback_plan;
#[cfg(any(test, feature = "own-o0-line-model"))]
mod line_callback_scalar;
#[cfg(any(test, feature = "own-o0-line-model"))]
mod line_contract_emit;
#[cfg(any(test, feature = "own-o0-line-model"))]
pub(super) mod line_exit_linked;
#[cfg(any(test, feature = "own-o0-line-report-model"))]
pub(super) mod line_report_linked;
mod loop_artifact;
#[cfg(test)]
mod loop_fixed_smoke;
mod loop_flow;
mod loop_validate;
mod lower;
#[cfg(test)]
pub(crate) mod mixed_companion_reloc;
#[cfg(test)]
mod mixed_lower;
#[cfg(test)]
pub(crate) mod mixed_own_validate;
#[cfg(test)]
pub(crate) mod mixed_resource_reloc;
#[cfg(test)]
pub(crate) mod nested_companion_union;
#[cfg(test)]
mod nested_mixed_lower;
#[cfg(test)]
mod nested_mixed_reloc;
#[cfg(test)]
pub(crate) mod nested_own_validate;
#[cfg(test)]
pub(crate) mod nested_resource_actual;
mod object;
#[cfg(test)]
mod object_route_parity;
#[cfg(feature = "own-o0-experimental")]
pub(super) mod ordinary_fixed_copy_model;
#[cfg(feature = "own-o0-nominal-source-model")]
pub(super) mod ordinary_nominal_source_model;
#[cfg(any(test, feature = "own-o0-effects-experimental"))]
mod reloc_object;
#[cfg(any(test, feature = "own-o0-resource-model"))]
mod resource_abi;
#[cfg(any(test, feature = "own-o0-resource-model"))]
mod resource_emit;
#[cfg(any(test, feature = "own-o0-resource-model"))]
mod resource_lower;
#[cfg(any(test, feature = "own-o0-resource-model"))]
pub(crate) mod resource_reloc;
mod scalar_object;
mod scalar_wide_object;
#[cfg(test)]
mod selected_companion;
#[cfg(any(test, feature = "own-o0-line-report-model"))]
mod selected_copy_callback;
#[cfg(any(test, feature = "own-o0-experimental"))]
mod selected_copy_emit;
#[cfg(any(test, feature = "own-o0-partial-shared-slice-model"))]
pub(super) mod shared_slice;
#[cfg(any(test, feature = "own-o0-typed-sequence-profile-model"))]
mod single_mutation_caller;
#[cfg(all(
    any(test, feature = "own-o0-typed-sequence-profile-model"),
    target_os = "linux",
    target_arch = "x86_64"
))]
pub(crate) mod single_vector_caller;
#[cfg(any(test, feature = "own-o0-stream-report-model"))]
mod stream_callback_plan;
#[cfg(any(test, feature = "own-o0-stream-report-model"))]
mod stream_combined_manifest;
#[cfg(any(test, feature = "own-o0-stream-report-model"))]
mod stream_link_plan;
#[cfg(any(test, feature = "own-o0-stream-report-model"))]
mod stream_model_corpus;
#[cfg(any(test, feature = "own-o0-stream-report-model"))]
pub(super) mod stream_model_link;
#[cfg(any(test, feature = "own-o0-stream-report-model"))]
mod stream_object;
#[cfg(any(test, feature = "own-o0-stream-report-model"))]
mod stream_report_abi;
#[cfg(any(test, feature = "own-o0-stream-report-model"))]
mod stream_report_emit;
#[cfg(any(test, feature = "own-o0-stream-report-model"))]
mod stream_source_trace;
#[cfg(any(test, feature = "own-o0-stream-report-model"))]
mod stream_stack_watch_plan;
#[cfg(any(test, feature = "own-o0-experimental"))]
mod sum_copy;
#[cfg(feature = "own-o0-nominal-mixed-unified-model")]
pub use sum_copy::{
    MixedNominalByValueRoute, OwnO0UnifiedMixedByValueModel, OwnO0UnifiedMixedByValueModelReport,
    model_experimental_own_o0_unified_mixed_byvalue,
};
#[cfg(feature = "own-o0-nominal-copy-locals-model")]
pub use sum_copy::{
    NominalCopyLocalAssignment, NominalCopyPacketProfile, OwnO0NominalCopyLocalModel,
    OwnO0NominalCopyLocalModelReport, model_experimental_own_o0_nominal_copy_locals,
};
#[cfg(feature = "own-o0-nominal-mixed-build-admission-model")]
pub use sum_copy::{
    OwnO0MixedBuildAdmissionModel, OwnO0MixedBuildAdmissionReport,
    model_experimental_own_o0_mixed_build_admission,
};
#[cfg(feature = "own-o0-nominal-mixed-build-output")]
pub use sum_copy::{OwnO0MixedBuildArtifact, prepare_experimental_own_o0_mixed_build};
#[cfg(feature = "own-o0-nominal-mixed-byvalue-model")]
pub use sum_copy::{
    OwnO0MixedNominalByValueModel, model_experimental_own_o0_mixed_nominal_byvalue,
};
#[cfg(feature = "own-o0-nominal-build-output")]
pub use sum_copy::{OwnO0NominalBuildArtifact, prepare_experimental_own_o0_nominal_build};
#[cfg(feature = "own-o0-nominal-call-model")]
pub use sum_copy::{
    OwnO0NominalCallModel, OwnO0NominalCallModelReport, model_experimental_own_o0_nominal_call,
};
#[cfg(feature = "own-o0-nominal-nonexec-publication")]
pub use sum_copy::{
    OwnO0NominalNonexecutingArtifact, OwnO0NominalOutputDirectory,
    prepare_experimental_own_o0_nominal_nonexecuting,
};
#[cfg(feature = "own-o0-nominal-register-model")]
pub use sum_copy::{
    OwnO0RegisterNominalCallModel, model_experimental_own_o0_register_nominal_call,
};
#[cfg(feature = "own-o0-nominal-unified-model")]
pub use sum_copy::{
    OwnO0UnifiedNominalCallModel, OwnO0UnifiedNominalCallModelReport, UnifiedNominalModelRoute,
    model_experimental_own_o0_unified_nominal_call,
};
#[cfg(feature = "own-o0-nominal-unified-held-model")]
pub use sum_copy::{OwnO0UnifiedNominalHeldModel, model_experimental_own_o0_unified_nominal_held};
#[cfg(feature = "own-o0-nominal-call-wide-model")]
pub use sum_copy::{
    OwnO0WideNominalCallModel, OwnO0WideNominalCallModelReport,
    model_experimental_own_o0_wide_nominal_call,
};
#[cfg(all(
    any(
        feature = "own-o0-single-mutation-held-preflight",
        feature = "own-o0-single-ordinary-held-preflight",
        feature = "own-o0-composed-ordinary-held-preflight"
    ),
    target_os = "linux",
    target_arch = "x86_64"
))]
#[path = "single_vector_caller/held_descriptors.rs"]
mod held_sequence_descriptors;
#[cfg(feature = "own-o0-typed-append-model")]
pub(super) mod typed_append_model;
#[cfg(all(test, feature = "own-o0-typed-append-model"))]
mod typed_append_runtime_metadata;
#[cfg(feature = "own-o0-typed-heap-map-model")]
pub(super) mod typed_heap_map_model;
#[cfg(any(
    feature = "own-o0-typed-heap-map-model",
    feature = "own-o0-legacy-map-model"
))]
mod typed_heap_map_runtime_binding;
#[cfg(all(test, feature = "own-o0-typed-heap-map-model"))]
mod typed_heap_map_runtime_metadata;
#[cfg(feature = "own-o0-typed-heap-set-model")]
pub(super) mod typed_heap_set_model;
#[cfg(feature = "own-o0-typed-heap-set-model")]
mod typed_heap_set_runtime_binding;
#[cfg(all(test, feature = "own-o0-typed-heap-set-model"))]
mod typed_heap_set_runtime_metadata;
#[cfg(any(test, feature = "own-o0-effects-experimental"))]
mod typed_mutation_emit;
#[cfg(feature = "own-o0-typed-mutation-model")]
pub(super) mod typed_mutation_model;
#[cfg(any(test, feature = "own-o0-effects-experimental"))]
mod typed_mutation_reloc;
#[cfg(test)]
mod typed_mutation_validate;
#[cfg(any(test, feature = "own-o0-effects-experimental"))]
mod typed_resource_abi;
#[cfg(any(test, feature = "own-o0-effects-experimental"))]
mod typed_resource_lower;
#[cfg(all(test, target_os = "linux", target_arch = "x86_64"))]
mod typed_scoped_actual_validate;
#[cfg(any(test, feature = "own-o0-scoped-loan-model"))]
mod typed_scoped_descriptor;
#[cfg(feature = "own-o0-scoped-loan-model")]
pub(super) mod typed_scoped_model;
#[cfg(any(
    all(test, feature = "own-o0-scoped-loan-model"),
    feature = "own-o0-scoped-original-model"
))]
pub(super) mod typed_scoped_original_observe;
#[cfg(feature = "own-o0-typed-sequence-profile-model")]
pub(super) mod typed_sequence_profile_model;
#[cfg(all(test, feature = "own-o0-typed-mutation-model"))]
mod typed_tail_runtime_metadata;
#[cfg(all(
    any(test, feature = "own-o0-typed-text-model"),
    target_os = "linux",
    target_arch = "x86_64"
))]
mod typed_text_actual_validate;
#[cfg(any(test, feature = "own-o0-effects-experimental"))]
mod typed_text_loan_emit;
#[cfg(any(test, feature = "own-o0-effects-experimental"))]
mod typed_text_loan_reloc;
#[cfg(feature = "own-o0-typed-text-model")]
pub(super) mod typed_text_model;
#[cfg(feature = "own-o0-typed-text-model")]
pub(super) mod typed_text_runtime_binding;
#[cfg(all(test, feature = "own-o0-typed-text-model"))]
mod typed_text_runtime_metadata;
#[cfg(any(test, feature = "own-o0-effects-experimental"))]
mod typed_vector_emit;
#[cfg(feature = "own-o0-typed-vector-model")]
pub(super) mod typed_vector_model;
#[cfg(any(test, feature = "own-o0-effects-experimental"))]
mod typed_vector_reloc;
#[cfg(any(test, feature = "own-o0-typed-vector-model"))]
mod typed_vector_retained;
#[cfg(any(
    feature = "own-o0-typed-vector-model",
    feature = "own-o0-scalar-stream-model"
))]
mod typed_vector_runtime_binding;
#[cfg(test)]
mod typed_vector_validate;
mod validate;
#[cfg(test)]
mod verified_link;
mod wide_call_catalog;
mod wide_direct;
#[cfg(test)]
mod wide_direct_fixed_smoke;
#[cfg(any(test, feature = "own-o0-effects-experimental"))]
mod wide_map_abi;
#[cfg(any(test, feature = "own-o0-effects-experimental"))]
mod wide_map_emit;
#[cfg(any(test, feature = "own-o0-effects-experimental"))]
mod wide_map_reloc;
#[cfg(all(
    any(
        test,
        feature = "own-o0-typed-heap-map-model",
        feature = "own-o0-legacy-map-model"
    ),
    unix
))]
mod wide_map_validate;
mod wide_validate;
mod width;
mod width_abi;
mod width_emit;
#[cfg(test)]
mod width_fixed_smoke;
mod width_lower;
mod width_validate;
mod word_width;

use rable_logic::VerifiedProgram;
use rable_mir::{Place, Program, Statement, Terminator, Ty};

#[cfg(test)]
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
#[cfg(test)]
struct ValidatedArtifact(Artifact);
#[cfg(test)]
impl ValidatedArtifact {
    fn bytes(&self) -> &[u8] {
        self.0.bytes()
    }
}
#[cfg(test)]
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
