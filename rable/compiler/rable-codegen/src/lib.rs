//! Native emitter for verified, closed Rable programs.
//!
//! Linux images have a parameterless `main`; freestanding objects export one
//! selected closed function. See the crate README for both ABI boundaries.
#[cfg(any(
    test,
    feature = "legacy-cranelift",
    all(
        target_os = "linux",
        target_arch = "x86_64",
        any(feature = "own-o0-prefix-model", feature = "own-o0-line-model")
    )
))]
mod freestanding;
#[cfg(any(test, feature = "legacy-cranelift"))]
mod lower;
#[cfg(all(test, target_os = "linux", target_arch = "x86_64"))]
mod mini_compiler_fixture;
#[cfg(all(test, target_os = "linux", target_arch = "x86_64"))]
mod mini_path_fixed_plan;
#[cfg(all(
    any(test, feature = "own-o0-experimental"),
    target_os = "linux",
    target_arch = "x86_64"
))]
mod o0;
#[cfg(all(
    feature = "own-o0-bulk-stream-nonexec",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::implicit_bulk_stream_link::OwnBulkStreamOutputDirectory;
#[cfg(all(
    feature = "own-o0-bulk-stream-linked",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::implicit_bulk_stream_link::{
    OwnBulkStreamLinkedModel, model_experimental_own_bulk_stream_linked,
};
#[cfg(all(
    feature = "own-o0-bulk-stream-native-preflight",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::implicit_bulk_stream_link::{
    OwnBulkStreamNativePreflight, OwnBulkStreamPartialFault, OwnBulkStreamRegularCase,
    prepare_experimental_own_bulk_stream_native_preflight,
};
#[cfg(all(
    feature = "own-o0-bulk-stream-validate-preflight",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::implicit_bulk_stream_link::{
    OwnBulkStreamValidateObservation, OwnBulkStreamValidatePhase,
};
#[cfg(all(
    feature = "own-o0-bulk-stream-object",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::implicit_bulk_stream_object::{
    OwnBulkStreamObject, compile_experimental_own_bulk_stream_object,
};
#[cfg(all(
    any(test, feature = "own-o0-prefix-model", feature = "own-o0-line-model"),
    target_os = "linux",
    target_arch = "x86_64"
))]
mod ordinary_text_binding;
#[cfg(all(
    feature = "own-o0-dynamic-fixed-shared-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::dynamic_fixed_shared_array::{
    OwnO0DynamicFixedSharedModel, model_experimental_own_o0_dynamic_fixed_shared_array,
};
#[cfg(all(
    feature = "own-o0-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::experimental::{OwnO0Artifact, OwnO0Error, OwnO0Route, compile_experimental_own_o0};

#[cfg(all(
    feature = "own-o0-effects-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::experimental_effect::{
    OwnO0EffectObject, OwnO0EffectObjectRoute, OwnO0MutationObject,
    compile_experimental_own_effect_object, compile_experimental_own_mutation_object,
};
#[cfg(all(
    feature = "own-o0-effects-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::experimental_heap::{
    OwnO0HeapDescriptor, OwnO0HeapObject, OwnO0HeapObjectRoute, OwnO0HeapProof,
    compile_experimental_own_heap_object,
};
#[cfg(all(
    feature = "own-o0-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::experimental_object::{
    OwnO0ObjectArtifact, OwnO0ObjectRoute, compile_experimental_own_o0_object,
};
#[cfg(all(
    feature = "own-o0-typed-heap-map-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::experimental_publish::publish_experimental_own_typed_heap_map_linked;
#[cfg(all(
    feature = "own-o0-typed-mutation-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::experimental_publish::publish_experimental_own_typed_mutation_linked;
#[cfg(all(
    feature = "own-o0-typed-text-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::experimental_publish::publish_experimental_own_typed_text_linked;
#[cfg(all(
    feature = "own-o0-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::experimental_publish::{OwnO0PublishError, publish_experimental_own_o0};
#[cfg(all(
    feature = "own-o0-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::experimental_replay::{
    OwnO0BuildEvidence, OwnO0ReplayBuildError, OwnO0ReplayBuildReport,
    build_experimental_own_o0_linear, build_experimental_own_o0_portable,
};
#[cfg(all(
    feature = "own-o0-resource-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::experimental_publish::{
    build_own_resource_profile, publish_experimental_own_byte_resource_linked,
};
#[cfg(all(
    feature = "own-o0-typed-heap-set-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::experimental_publish::{
    publish_experimental_own_typed_heap_set_linked, publish_own_heap_set_profile_linked,
};
#[cfg(all(
    feature = "own-o0-effects-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::experimental_scoped::{
    OwnO0ScopedObject, OwnO0ScopedObjectRoute, OwnO0ScopedProof,
    compile_experimental_own_scoped_object,
};
#[cfg(all(
    feature = "own-o0-partial-shared-slice-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::shared_slice::{
    OwnO0PartialSharedSliceModel, model_experimental_own_o0_partial_shared_slice,
};
#[cfg(all(
    feature = "own-o0-original-byte-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
mod own_original_byte_report;
#[cfg(all(
    feature = "own-o0-original-byte-nonexec-publication",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::implicit_byte_owner_threshold_link::full_effects::original_model::runtime_binding::OwnO0ByteOutputDirectory;
#[cfg(all(
    feature = "own-o0-original-byte-build",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::implicit_byte_owner_threshold_link::full_effects::original_model::runtime_binding::{
    OwnO0OriginalByteBuildArtifact, prepare_own_original_byte_build,
};
#[cfg(all(
    feature = "own-o0-original-byte-replay",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::implicit_byte_owner_threshold_link::full_effects::original_model::runtime_binding::{
    OwnO0OriginalByteModelArtifact, capture_own_original_byte_model,
};
#[cfg(all(
    feature = "own-o0-file-buffer-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::implicit_file_owner_threshold_link::{
    OwnO0FileBufferModelPolicy, OwnO0FileBufferModelReport, OwnO0PathValidFileBufferLinkedArtifact,
    OwnO0PathValidFileRuntimeCorrespondence, OwnO0RawFileBufferLinkedArtifact,
    OwnO0RawFileRuntimeCorrespondence, OwnO0Utf8FileBufferLinkedArtifact,
    OwnO0Utf8FileRuntimeCorrespondence, compile_experimental_own_path_valid_file_buffer_linked,
    compile_experimental_own_raw_file_buffer_linked,
    compile_experimental_own_utf8_file_buffer_linked, validate_experimental_own_file_buffer,
    validate_experimental_own_path_valid_file_buffer_runtime,
    validate_experimental_own_raw_file_buffer_runtime,
    validate_experimental_own_utf8_file_buffer_runtime,
};
#[cfg(all(
    feature = "own-o0-original-file-combined-build",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::implicit_file_owner_threshold_link::{
    OwnO0OriginalCombinedFileBuildArtifact, prepare_own_original_combined_file_build,
};
#[cfg(all(
    feature = "own-o0-original-file-combined-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::implicit_file_owner_threshold_link::{
    OwnO0OriginalCombinedFileModelData, OwnO0OriginalCombinedFileModelReport,
    capture_own_original_combined_file_model,
};
#[cfg(all(
    feature = "own-o0-original-file-build-admission",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::implicit_file_owner_threshold_link::{
    OwnO0OriginalFileAdmissionData, OwnO0OriginalFileAdmissionReport, OwnO0OriginalFileMode,
    capture_own_original_file_admission_data,
};
#[cfg(all(
    feature = "own-o0-original-file-build",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::implicit_file_owner_threshold_link::{
    OwnO0OriginalFileBuildArtifact, prepare_own_original_file_build,
};

#[cfg(all(
    feature = "own-o0-scalar-stream-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::implicit_stream_loop_link::{
    OwnO0ScalarStreamCoveragePhase, OwnO0ScalarStreamCoverageReport, OwnO0ScalarStreamCoverageRow,
    OwnO0ScalarStreamLinkedArtifact, OwnO0ScalarStreamModelReport, OwnO0ScalarStreamPolicy,
    OwnO0ScalarStreamReserve, compile_experimental_own_scalar_stream_linked,
    validate_experimental_own_scalar_stream,
};
#[cfg(all(
    feature = "own-o0-legacy-map-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::legacy_heap_map_model::{
    OwnO0LegacyHeapMapHistory, OwnO0LegacyHeapMapLinkedArtifact, OwnO0LegacyHeapMapModelReport,
    compile_experimental_own_legacy_heap_map_linked, validate_experimental_own_legacy_heap_map,
};
#[cfg(all(
    feature = "own-o0-original-line-build",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::line_exit_linked::{OwnO0LineStdioBuildReport, build_experimental_own_line_stdio_elf};
#[cfg(all(
    feature = "own-o0-line-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::line_exit_linked::{
    OwnO0LineStdioLinkedArtifact, OwnO0LineStdioModelReport,
    compile_experimental_own_line_stdio_linked, validate_experimental_own_line_stdio,
};

#[cfg(all(
    feature = "own-o0-line-report-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::line_report_linked::{
    OwnO0LineReportLinkedArtifact, OwnO0LineReportModelReport,
    compile_experimental_own_line_report_linked, validate_experimental_own_line_report,
};
#[cfg(all(
    feature = "own-o0-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::ordinary_fixed_copy_model::{
    OwnO0FixedCopyModel, model_experimental_own_o0_fixed_copy,
};
#[cfg(all(
    feature = "own-o0-nominal-source-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::ordinary_nominal_source_model::{
    NominalSourceCall, NominalSourceWords, OwnO0NominalCallSourceModel,
    model_experimental_own_o0_nominal_call_source,
};
#[cfg(all(
    feature = "own-o0-stream-report-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::stream_model_link::{
    OwnO0StreamReportLinkedArtifact, OwnO0StreamReportModelReport,
    compile_experimental_own_stream_report_linked, validate_experimental_own_stream_report,
};
#[cfg(all(
    feature = "own-o0-typed-append-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::typed_append_model::{
    OwnO0TypedAppendHistory, OwnO0TypedAppendLinkedArtifact, OwnO0TypedAppendModelReport,
    OwnO0TypedAppendOutcome, OwnO0TypedAppendRuntimeCorrespondence,
    compile_experimental_own_typed_append_linked, validate_experimental_own_typed_append_model,
};
#[cfg(all(
    feature = "own-o0-typed-heap-map-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::typed_heap_map_model::{
    OwnO0TypedHeapMapHistory, OwnO0TypedHeapMapLinkedArtifact, OwnO0TypedHeapMapModelReport,
    compile_experimental_own_typed_heap_map_linked, validate_experimental_own_typed_heap_map,
};
#[cfg(all(
    feature = "own-o0-typed-heap-set-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::typed_heap_set_model::{
    OwnO0TypedHeapSetHistory, OwnO0TypedHeapSetLinkedArtifact, OwnO0TypedHeapSetModelReport,
    compile_experimental_own_typed_heap_set_linked, validate_experimental_own_typed_heap_set,
};
#[cfg(all(
    feature = "own-o0-typed-mutation-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::typed_mutation_model::{
    OwnO0TypedMutationHistory, OwnO0TypedMutationLinkedArtifact, OwnO0TypedMutationModelReport,
    OwnO0TypedMutationOutcome, compile_experimental_own_typed_mutation_linked,
    validate_experimental_own_typed_mutation_model,
};
#[cfg(all(
    feature = "own-o0-scoped-loan-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::typed_scoped_model::{
    OwnO0ScopedLoanHistory, OwnO0ScopedLoanLinkedArtifact, OwnO0ScopedLoanModelReport,
    OwnO0ScopedLoanOutcome, compile_experimental_own_scoped_loan_linked,
    validate_experimental_own_scoped_loan_model,
};
#[cfg(all(
    feature = "own-o0-scoped-original-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::typed_scoped_original_observe::{
    OwnO0OriginalScopedHistory, OwnO0OriginalScopedLinkedModel, OwnO0OriginalScopedModelReport,
    OwnO0OriginalScopedOutcome, OwnO0OriginalScopedPlan,
    compile_experimental_own_original_scoped_linked_model,
    prepare_experimental_own_original_scoped_plan, validate_experimental_own_original_scoped_model,
};
#[cfg(all(
    feature = "own-o0-typed-text-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::typed_text_model::{
    OwnO0TypedTextHistory, OwnO0TypedTextLinkedArtifact, OwnO0TypedTextModelReport,
    OwnO0TypedTextOutcome, compile_experimental_own_typed_text_linked,
    validate_experimental_own_typed_text_model,
};
#[cfg(all(
    feature = "own-o0-typed-text-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::typed_text_runtime_binding::OwnO0TypedTextRuntimeCorrespondence;
#[cfg(all(
    feature = "own-o0-typed-vector-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::typed_vector_model::{
    OwnO0TypedVectorHistory, OwnO0TypedVectorLinkedArtifact, OwnO0TypedVectorModelReport,
    OwnO0TypedVectorOutcome, compile_experimental_own_typed_vector_linked,
    validate_experimental_own_typed_vector_model,
};
#[cfg(all(
    feature = "own-o0-nominal-mixed-unified-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::{
    MixedNominalByValueRoute, OwnO0UnifiedMixedByValueModel, OwnO0UnifiedMixedByValueModelReport,
    model_experimental_own_o0_unified_mixed_byvalue,
};
#[cfg(all(
    feature = "own-o0-nominal-copy-locals-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::{
    NominalCopyLocalAssignment, NominalCopyPacketProfile, OwnO0NominalCopyLocalModel,
    OwnO0NominalCopyLocalModelReport, model_experimental_own_o0_nominal_copy_locals,
};
#[cfg(all(
    feature = "own-o0-nominal-mixed-build-admission-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::{
    OwnO0MixedBuildAdmissionModel, OwnO0MixedBuildAdmissionReport,
    model_experimental_own_o0_mixed_build_admission,
};
#[cfg(all(
    feature = "own-o0-nominal-mixed-build-output",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::{OwnO0MixedBuildArtifact, prepare_experimental_own_o0_mixed_build};
#[cfg(all(
    feature = "own-o0-nominal-mixed-byvalue-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::{OwnO0MixedNominalByValueModel, model_experimental_own_o0_mixed_nominal_byvalue};
#[cfg(all(
    feature = "own-o0-nominal-build-output",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::{OwnO0NominalBuildArtifact, prepare_experimental_own_o0_nominal_build};
#[cfg(all(
    feature = "own-o0-nominal-call-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::{
    OwnO0NominalCallModel, OwnO0NominalCallModelReport, model_experimental_own_o0_nominal_call,
};
#[cfg(all(
    feature = "own-o0-nominal-nonexec-publication",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::{
    OwnO0NominalNonexecutingArtifact, OwnO0NominalOutputDirectory,
    prepare_experimental_own_o0_nominal_nonexecuting,
};
#[cfg(all(
    feature = "own-o0-nominal-register-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::{OwnO0RegisterNominalCallModel, model_experimental_own_o0_register_nominal_call};
#[cfg(all(
    feature = "own-o0-nominal-unified-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::{
    OwnO0UnifiedNominalCallModel, OwnO0UnifiedNominalCallModelReport, UnifiedNominalModelRoute,
    model_experimental_own_o0_unified_nominal_call,
};
#[cfg(all(
    feature = "own-o0-nominal-unified-held-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::{OwnO0UnifiedNominalHeldModel, model_experimental_own_o0_unified_nominal_held};
#[cfg(all(
    feature = "own-o0-nominal-call-wide-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::{
    OwnO0WideNominalCallModel, OwnO0WideNominalCallModelReport,
    model_experimental_own_o0_wide_nominal_call,
};
#[cfg(all(
    feature = "own-o0-original-byte-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use own_original_byte_report::{
    OwnO0OriginalByteModelMode, OwnO0OriginalByteModelReport, model_own_original_byte_buffer,
};

#[cfg(all(
    feature = "own-o0-typed-sequence-profile-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::typed_sequence_profile_model::{
    OwnO0OriginalTypedSequenceModelReport, validate_experimental_own_original_typed_sequence_model,
};
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod typed_sequence_profile_classifier;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub use typed_sequence_profile_classifier::{
    OwnO0OriginalTypedSequenceRoute, classify_experimental_own_original_typed_sequence,
};

#[cfg(all(
    feature = "own-o0-single-typed-sequence-artifact",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::typed_sequence_profile_model::{
    OwnO0OriginalSingleTypedSequenceModelArtifact,
    with_experimental_own_original_single_typed_sequence_model_artifact,
};

#[cfg(all(
    feature = "own-o0-single-typed-sequence-nonexec",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::typed_sequence_profile_model::{
    OwnO0SingleTypedSequenceCaptureError, OwnO0SingleTypedSequenceOutputDirectory,
};

#[cfg(all(
    feature = "own-o0-single-typed-sequence-native-preflight",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::typed_sequence_profile_model::OwnO0SingleTypedSequenceNativePreflightData;

#[cfg(all(
    feature = "own-o0-single-mutation-held-preflight",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::single_vector_caller::mutation::{
    OwnO0SingleMutationHeldPreflightData, with_experimental_own_single_mutation_held_preflight,
};

#[cfg(all(
    feature = "own-o0-single-ordinary-held-preflight",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::single_vector_caller::linked::held_preflight::{
    OwnO0SingleOrdinaryHeldPreflightData, with_experimental_own_single_ordinary_held_preflight,
};
#[cfg(all(
    feature = "own-o0-composed-ordinary-held-preflight",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::typed_vector_model::held_preflight::{
    OwnO0ComposedOrdinaryHeldPreflightData, with_experimental_own_composed_ordinary_held_preflight,
};

#[cfg(all(
    feature = "own-o0-single-mixed-build-data",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::typed_sequence_profile_model::{
    OwnO0SingleMixedBuildData, OwnO0SingleMixedWitnessCounts,
};

#[cfg(all(
    feature = "own-o0-single-mixed-build",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::typed_sequence_profile_model::{
    OwnO0SingleMixedBuildDirectory, OwnO0SingleMixedBuildError, OwnO0SingleMixedBuildReport,
    build_experimental_own_single_mixed_model_elf,
};

#[cfg(all(test, target_os = "linux", target_arch = "x86_64"))]
mod path_pair_start_fixture;
#[cfg(any(test, feature = "legacy-cranelift"))]
mod scalar_entry;
#[cfg(any(
    test,
    feature = "legacy-cranelift",
    all(
        target_os = "linux",
        target_arch = "x86_64",
        feature = "own-o0-experimental"
    )
))]
mod shared_ref;

#[cfg(any(test, feature = "legacy-cranelift"))]
use cranelift_codegen::{ir, isa, settings};
#[cfg(any(test, feature = "legacy-cranelift"))]
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
#[cfg(any(test, feature = "legacy-cranelift"))]
use cranelift_module::{Linkage, Module, default_libcall_names};
#[cfg(any(test, feature = "legacy-cranelift"))]
use cranelift_object::{ObjectBuilder, ObjectModule};
#[cfg(any(test, feature = "legacy-cranelift"))]
use rable_logic::VerifiedProgram;
#[cfg(any(test, feature = "legacy-cranelift"))]
use rable_mir::{Expr, ExprKind, Function, Place, Program, Statement, Terminator, Ty};
#[cfg(any(test, feature = "legacy-cranelift"))]
use std::collections::{BTreeMap, BTreeSet, VecDeque};
// Retain the old crate-private helper names for existing callers.
// They are not additional producer, publication, or proof authorities.
#[cfg(any(
    test,
    feature = "legacy-cranelift",
    all(
        target_os = "linux",
        target_arch = "x86_64",
        any(
            feature = "own-o0-line-model",
            feature = "own-o0-prefix-model",
            feature = "own-o0-scalar-stream-model",
            feature = "own-o0-file-buffer-model",
            feature = "own-o0-typed-vector-model",
            feature = "own-o0-legacy-map-model",
            feature = "own-o0-typed-heap-map-model",
            feature = "own-o0-typed-heap-set-model"
        )
    )
))]
mod native_link;
#[cfg(all(
    any(test, feature = "own-o0-stream-report-model"),
    target_os = "linux",
    target_arch = "x86_64"
))]
use native_link::START;
#[cfg(any(test, feature = "legacy-cranelift"))]
use native_link::link;
#[cfg(all(
    any(test, feature = "legacy-cranelift"),
    target_os = "linux",
    target_arch = "x86_64"
))]
use native_link::link_file_prefix_parts;
#[cfg(any(
    test,
    all(
        any(
            feature = "legacy-cranelift",
            feature = "own-o0-scalar-stream-model",
            feature = "own-o0-stream-report-model",
            feature = "own-o0-file-buffer-model",
            feature = "own-o0-typed-vector-model",
            feature = "own-o0-legacy-map-model",
            feature = "own-o0-typed-heap-map-model",
            feature = "own-o0-typed-heap-set-model"
        ),
        target_os = "linux",
        target_arch = "x86_64"
    )
))]
use native_link::link_parts;
#[cfg(all(test, target_os = "linux", target_arch = "x86_64"))]
use native_link::link_parts_inner;
#[cfg(any(
    test,
    all(
        any(feature = "legacy-cranelift", feature = "own-o0-line-model"),
        target_os = "linux",
        target_arch = "x86_64"
    )
))]
use native_link::link_parts_with_helper;
#[cfg(test)]
use native_link::run;
#[cfg(any(
    test,
    all(
        feature = "legacy-cranelift",
        target_os = "linux",
        target_arch = "x86_64"
    )
))]
use std::fs;
#[cfg(any(test, feature = "legacy-cranelift"))]
use std::path::Path;
#[cfg(any(
    test,
    all(
        feature = "legacy-cranelift",
        target_os = "linux",
        target_arch = "x86_64"
    )
))]
use std::process::Command;

/// Lower admitted MIR, assemble the fixed Linux entry stub and atomically
/// install a static x86-64 ELF at `output`. Failure leaves the previous file
/// untouched. No source text is interpolated into commands or assembler.
#[cfg(any(test, feature = "legacy-cranelift"))]
pub fn emit_elf(program: &VerifiedProgram, output: &Path) -> Result<(), String> {
    let p = program.program();
    let object = object_for_graph(
        p,
        graph(p)?,
        NativeTarget::Linux,
        |name, id| program.check_proved(name, id),
        |name, block| program.block_unreachable(name, block),
    )?;
    link(&object, output)
}

#[cfg(any(test, feature = "legacy-cranelift"))]
fn entry(program: &Program) -> Result<&Function, String> {
    let mut mains = program.functions.iter().filter(|f| f.name == "main");
    let main = mains.next().ok_or("missing main function")?;
    if mains.next().is_some() || !main.params.is_empty() {
        return Err("native entry requires exactly one parameterless main".into());
    }
    if !(main.ret.is_integer() || matches!(main.ret, Ty::Unit | Ty::Bool)) {
        return Err("unsupported native entry result type".into());
    }
    // A verified body is conditional on its contract. There is no caller to
    // discharge entry preconditions in a standalone image.
    if !main
        .requires
        .iter()
        .all(|p| p.ty == Ty::Bool && p.kind == ExprKind::Bool(true))
    {
        return Err("native main requires an empty or literal-true precondition".into());
    }
    Ok(main)
}

#[cfg(any(test, feature = "legacy-cranelift"))]
fn field_scalar(t: &Ty) -> bool {
    t.is_integer() || *t == Ty::Bool
}
#[cfg(any(test, feature = "legacy-cranelift"))]
fn call_scalar(t: &Ty) -> bool {
    field_scalar(t) || matches!(t, Ty::Enum { .. })
}

#[cfg(any(test, feature = "legacy-cranelift"))]
const MAX_ABI_WORDS: usize = 32;

#[cfg(any(test, feature = "legacy-cranelift"))]
fn identifier(name: &str) -> bool {
    let mut bytes = name.bytes();
    bytes
        .next()
        .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
        && bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

#[cfg(any(test, feature = "legacy-cranelift"))]
fn record_fields(ty: &Ty) -> Result<&[(String, Ty)], String> {
    let Ty::Record { fields, .. } = ty else {
        return Err("native record type expected".into());
    };
    record_layout(ty)?;
    Ok(fields)
}

#[cfg(any(test, feature = "legacy-cranelift"))]
fn record_layout(ty: &Ty) -> Result<rable_mir::RecordLayout, String> {
    ty.record_layout()
        .ok_or("unsupported native bounded record layout".into())
}

#[cfg(any(test, feature = "legacy-cranelift"))]
fn record_words(ty: &Ty) -> Result<usize, String> {
    Ok(record_layout(ty)?.words)
}

/// Width of a legal owned record field. Zero-width arrays are
/// genuine values, but the enclosing record itself always has storage.
#[cfg(any(test, feature = "legacy-cranelift"))]
fn record_field_words(ty: &Ty) -> Result<usize, String> {
    match ty {
        t if field_scalar(t) => Ok(1),
        Ty::Array(element, n)
            if field_scalar(element) && *n <= rable_mir::MAX_RECORD_ARRAY_ELEMENTS =>
        {
            Ok(*n)
        }
        Ty::Record { .. } => record_words(ty),
        t if record_array(t) => owned_array_words(t),
        _ => Err("unsupported native owned record field type".into()),
    }
}

/// Exact number of stored words for an owned array. Scalar arrays retain
/// their existing context-specific length caps; record arrays have a shared
/// finite layout and a nonzero stride even at length zero.
#[cfg(any(test, feature = "legacy-cranelift"))]
fn owned_array_words(ty: &Ty) -> Result<usize, String> {
    match ty {
        Ty::Array(element, len) if field_scalar(element) => Ok(*len),
        Ty::Array(..) => ty
            .owned_record_array_layout()
            .map(|layout| layout.words)
            .ok_or("unsupported native owned record array layout".into()),
        _ => Err("native owned array type expected".into()),
    }
}

#[cfg(any(test, feature = "legacy-cranelift"))]
fn record_array(ty: &Ty) -> bool {
    matches!(ty, Ty::Array(element, _) if matches!(element.as_ref(), Ty::Record { .. }))
}

#[cfg(any(test, feature = "legacy-cranelift"))]
fn record_or_array(ty: &Ty) -> bool {
    matches!(ty, Ty::Record { .. }) || record_array(ty)
}

#[cfg(any(test, feature = "legacy-cranelift"))]
fn nominal_aggregate(ty: &Ty) -> bool {
    record_or_array(ty) || matches!(ty, Ty::Sum { .. })
}

#[cfg(any(test, feature = "legacy-cranelift"))]
fn record_field(ty: &Ty, index: usize) -> Result<(usize, usize, &Ty), String> {
    let layout = record_layout(ty)?;
    let fields = record_fields(ty)?;
    let (_, field) = fields
        .get(index)
        .ok_or("native record field index outside layout")?;
    let item = layout
        .fields
        .get(index)
        .ok_or("native record field layout missing")?;
    let expected = record_field_words(field)?;
    if item.words != expected
        || item
            .offset
            .checked_add(item.words)
            .is_none_or(|end| end > layout.words)
    {
        return Err("native record projection layout mismatch".into());
    }
    Ok((item.offset, item.words, field))
}

/// Validate an owned write place independently of reachability and proof
/// admission; the layout helper confers no ownership or mutation permission.
#[cfg(any(test, feature = "legacy-cranelift"))]
fn record_field_place(
    f: &Function,
    local: usize,
    path: &[usize],
    value_ty: &Ty,
) -> Result<(usize, usize), String> {
    let owner = f
        .locals
        .get(local)
        .ok_or("invalid native record field owner")?;
    if !owner.mutable || f.params.contains(&local) {
        return Err("native record field write requires mutable owned non-parameter local".into());
    }
    let (offset, terminal) = owner
        .ty
        .record_field_path(path)
        .ok_or("invalid native record field path")?;
    if terminal != value_ty {
        return Err("native record field write exact nominal/type mismatch".into());
    }
    let width = record_field_words(terminal)?;
    let root = record_words(&owner.ty)?;
    if offset.checked_add(width).is_none_or(|end| end > root) {
        return Err("native record field write outside root layout".into());
    }
    Ok((offset, width))
}

/// Resolve an indexed field to an owned array interval. The index guard
/// must use this array's relative length, not the enclosing record size.
#[cfg(any(test, feature = "legacy-cranelift"))]
fn record_field_index_place(
    f: &Function,
    local: usize,
    path: &[usize],
    index: &Expr,
    value_ty: &Ty,
) -> Result<(usize, usize), String> {
    let owner = f
        .locals
        .get(local)
        .ok_or("invalid native indexed record owner")?;
    let (_, terminal) = owner
        .ty
        .record_field_path(path)
        .ok_or("invalid native indexed record path")?;
    let Ty::Array(element, len) = terminal else {
        return Err("native indexed record field must be an owned array".into());
    };
    if (!field_scalar(element) && !record_array(terminal))
        || element.as_ref() != value_ty
        || !matches!(index.ty, Ty::I64 | Ty::U64)
    {
        return Err("native indexed record field type or index mismatch".into());
    }
    let (offset, width) = record_field_place(f, local, path, terminal)?;
    if width != owned_array_words(terminal)? {
        return Err("native indexed record field length mismatch".into());
    }
    Ok((offset, *len))
}

#[cfg(any(test, feature = "legacy-cranelift"))]
fn enum_variants(ty: &Ty) -> Result<&[String], String> {
    let Ty::Enum { name, variants } = ty else {
        return Err("native enum type expected".into());
    };
    if !identifier(name) || variants.is_empty() || variants.len() > 16 {
        return Err("unsupported native enum name or variant count (1..=16)".into());
    }
    let mut seen = BTreeSet::new();
    if variants.iter().any(|v| !identifier(v) || !seen.insert(v)) {
        return Err("native enum variants must be distinct valid identifiers".into());
    }
    Ok(variants)
}

#[cfg(any(test, feature = "legacy-cranelift"))]
fn sum_layout(ty: &Ty) -> Result<rable_mir::SumLayout, String> {
    ty.sum_layout()
        .ok_or("unsupported native bounded owned sum layout".into())
}
#[cfg(any(test, feature = "legacy-cranelift"))]
fn sum_variants(ty: &Ty) -> Result<&[(String, Vec<Ty>)], String> {
    let Ty::Sum { variants, .. } = ty else {
        return Err("native sum type expected".into());
    };
    sum_layout(ty)?;
    Ok(variants)
}
#[cfg(any(test, feature = "legacy-cranelift"))]
fn sum_words(ty: &Ty) -> Result<usize, String> {
    Ok(sum_layout(ty)?.words)
}
/// Only an immediate sum payload may itself be a sum; record fields and
/// arrays keep their existing element profiles.
#[cfg(any(test, feature = "legacy-cranelift"))]
fn sum_payload_words(ty: &Ty) -> Result<usize, String> {
    match ty {
        Ty::Sum { .. } => sum_words(ty),
        _ => record_field_words(ty),
    }
}
#[cfg(any(test, feature = "legacy-cranelift"))]
fn sum_field(ty: &Ty, variant: usize, field: usize) -> Result<(usize, usize, &Ty), String> {
    let layout = sum_layout(ty)?;
    let variants = sum_variants(ty)?;
    let item = layout
        .variants
        .get(variant)
        .and_then(|v| v.fields.get(field))
        .ok_or("native sum payload index outside declaration")?;
    let field_ty = variants
        .get(variant)
        .and_then(|v| v.1.get(field))
        .ok_or("native sum payload type missing")?;
    let expected = sum_payload_words(field_ty)?;
    if item.offset == 0
        || item.words != expected
        || item
            .offset
            .checked_add(item.words)
            .is_none_or(|end| end > layout.words)
    {
        return Err("native sum field layout mismatch".into());
    }
    Ok((item.offset, item.words, field_ty))
}

/// Source-level argument shape, not a pointer ABI.
#[cfg(any(test, feature = "legacy-cranelift"))]
fn argument_words(t: &Ty) -> Result<usize, String> {
    match t {
        t if field_scalar(t) => Ok(1),
        Ty::Enum { .. } => {
            enum_variants(t)?;
            Ok(1)
        }
        Ty::Array(element, len) if field_scalar(element) && *len <= 16 => Ok(*len),
        t if record_array(t) => owned_array_words(t),
        Ty::Record { .. } => record_words(t),
        Ty::Sum { .. } => sum_words(t),
        t if t.borrowed_array().is_some() => Ok(1),
        t if t.borrowed_slice().is_some() => Ok(2),
        _ => Err("unsupported native argument type or array length (maximum 16 by value)".into()),
    }
}

/// None is the scalar RAX result convention (zero sentinel for Unit). Some(n) is a private
/// caller-owned result pointer, including Some(0) for an empty array.
#[cfg(any(test, feature = "legacy-cranelift"))]
fn aggregate_result_words(t: &Ty) -> Result<Option<usize>, String> {
    match t {
        t if call_scalar(t) => {
            argument_words(t)?;
            Ok(None)
        }
        Ty::Unit => Ok(None),
        Ty::Array(..) | Ty::Record { .. } | Ty::Sum { .. } => argument_words(t).map(Some),
        _ => Err("unsupported native result type".into()),
    }
}

#[cfg(any(test, feature = "legacy-cranelift"))]
fn signature_words(f: &Function) -> Result<usize, String> {
    let mut total = usize::from(aggregate_result_words(&f.ret)?.is_some());
    for n in &f.params {
        let local = f.locals.get(*n).ok_or("invalid parameter local")?;
        if local.mutable {
            return Err("cannot pass a mutable native parameter".into());
        }
        total = total
            .checked_add(argument_words(&local.ty)?)
            .filter(|n| *n <= MAX_ABI_WORDS)
            .ok_or("native signature exceeds 32 flattened ABI words")?;
    }
    Ok(total)
}

/// MIR annotates every typed occurrence with its nominal layout, including
/// constructor-only expressions. Reject inconsistent layouts even if a type
/// only occurs in an untaken branch or a contract.
#[cfg(any(test, feature = "legacy-cranelift"))]
fn validate_nominals(p: &Program, names: &BTreeMap<&str, usize>) -> Result<(), String> {
    validate_nominals_with_type_budget(p, names, 4_000_000)
}

#[cfg(any(test, feature = "legacy-cranelift"))]
fn validate_nominals_with_type_budget<'p>(
    p: &'p Program,
    names: &BTreeMap<&str, usize>,
    mut type_budget: usize,
) -> Result<(), String> {
    let mut layouts: BTreeMap<&'p str, &'p Ty> = BTreeMap::new();
    let mut budget = 4_000_000usize;
    fn register<'a>(
        ty: &'a Ty,
        names: &BTreeMap<&str, usize>,
        layouts: &mut BTreeMap<&'a str, &'a Ty>,
        type_budget: &mut usize,
        charge: bool,
    ) -> Result<(), String> {
        let expanded = charge
            && matches!(ty, Ty::Sum { variants, .. } if variants.iter().any(|(_, fields)|
                fields.iter().any(|child| matches!(child, Ty::Sum { .. }))));
        if expanded {
            // Validate this finite tree before counting its declared type
            // nodes, including metadata of every zero-width or inactive
            // field. A word-width estimate does not bound that work.
            sum_layout(ty)?;
            let mut work = vec![ty];
            while let Some(node) = work.pop() {
                *type_budget = type_budget
                    .checked_sub(1)
                    .ok_or("native nested sum layout work budget")?;
                match node {
                    Ty::Sum { variants, .. } => {
                        work.extend(variants.iter().flat_map(|(_, fields)| fields));
                    }
                    Ty::Record { fields, .. } => work.extend(fields.iter().map(|(_, ty)| ty)),
                    Ty::Array(element, _) => work.push(element.as_ref()),
                    _ => (),
                }
            }
        }
        // Descendants of this nested tree have already been counted,
        // but still register their exact identities. Standalone nonnested
        // annotations retain their previous accounting and checks.
        let charge = charge && !expanded;
        if charge {
            *type_budget = type_budget
                .checked_sub(1)
                .ok_or("native nominal type validation budget")?;
        }
        let name = match ty {
            Ty::Record { name, .. } => {
                let layout = record_layout(ty)?;
                if charge {
                    let work = layout
                        .words
                        .checked_mul(layout.depth + 1)
                        // Zero-word array fields still contribute bounded layout
                        // work. Account for all immediate fields at each level.
                        .and_then(|n| n.checked_mul(1 + 2 * rable_mir::MAX_RECORD_FIELDS))
                        .ok_or("native nominal type layout work overflow")?;
                    *type_budget = type_budget
                        .checked_sub(work)
                        .ok_or("native nominal layout work budget")?;
                }
                name
            }
            Ty::Enum { name, .. } => {
                enum_variants(ty)?;
                name
            }
            Ty::Sum { name, .. } => {
                if !expanded {
                    sum_layout(ty)?;
                }
                if charge {
                    *type_budget = type_budget
                        .checked_sub(1 + rable_mir::MAX_SUM_WORDS)
                        .ok_or("native sum layout work budget")?;
                }
                name
            }
            Ty::Array(inner, _) if record_array(ty) => {
                owned_array_words(ty)?;
                register(inner, names, layouts, type_budget, charge)?;
                return Ok(());
            }
            Ty::Array(inner, _) => {
                let mut inner = inner.as_ref();
                loop {
                    match inner {
                        Ty::Enum { .. }
                        | Ty::Sum { .. }
                        | Ty::Ref { .. }
                        | Ty::Slice(_)
                        | Ty::Record { .. } => {
                            return Err(
                                "native enum, sum, record, reference or unsized slice cannot be nested in an array".into(),
                            );
                        }
                        Ty::Array(t, _) => inner = t,
                        _ => break,
                    }
                }
                return Ok(());
            }
            Ty::Ref { .. } => {
                if ty.borrowed_array().is_none() && ty.borrowed_slice().is_none() {
                    return Err("unsupported native reference shape".into());
                }
                return Ok(());
            }
            Ty::Slice(element) if !field_scalar(element) => {
                return Err("unsupported native slice element type".into());
            }
            _ => return Ok(()),
        };
        if names.contains_key(name.as_str())
            || layouts.get(name.as_str()).is_some_and(|old| *old != ty)
        {
            return Err("conflicting nominal native type declaration".into());
        }
        // The entire record tree has already passed the independent bounded
        // layout helper. Register nested names globally as well, not merely
        // the outer nominal, so conflicting child layouts cannot hide here.
        if !layouts.contains_key(name.as_str()) && layouts.len() >= 1024 {
            return Err("native nominal declaration budget exceeded".into());
        }
        let already = layouts.insert(name, ty).is_some();
        if !already {
            match ty {
                Ty::Record { fields, .. } => {
                    for (_, child) in fields {
                        if record_or_array(child) {
                            register(child, names, layouts, type_budget, charge)?;
                        }
                    }
                }
                Ty::Sum { variants, .. } => {
                    for child in variants.iter().flat_map(|(_, fields)| fields) {
                        if nominal_aggregate(child) {
                            register(child, names, layouts, type_budget, charge)?;
                        }
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }
    for f in &p.functions {
        for ty in f
            .locals
            .iter()
            .map(|l| &l.ty)
            .chain(std::iter::once(&f.ret))
        {
            register(ty, names, &mut layouts, &mut type_budget, true)?;
        }
        let mut roots = Vec::<&Expr>::new();
        roots.extend(&f.requires);
        roots.extend(&f.ensures);
        for b in &f.blocks {
            roots.extend(&b.invariants);
            roots.extend(&b.decreases);
            for stmt in &b.statements {
                match stmt {
                    Statement::Call { args, .. } => roots.extend(args),
                    Statement::Assign { place, value } => {
                        if let Place::Local(n) = place {
                            let dest = f
                                .locals
                                .get(*n)
                                .ok_or("invalid native assignment destination")?;
                            if (nominal_aggregate(&dest.ty) || nominal_aggregate(&value.ty))
                                && dest.ty != value.ty
                            {
                                return Err("native aggregate assignment nominal mismatch".into());
                            }
                        }
                        if let Place::Index { local, index } = place {
                            let owner =
                                f.locals.get(*local).ok_or("invalid native indexed owner")?;
                            if record_array(&owner.ty) || matches!(value.ty, Ty::Record { .. }) {
                                if !owner.mutable
                                    || f.params.contains(local)
                                    || !matches!(&owner.ty, Ty::Array(t, _) if **t == value.ty)
                                    || !record_array(&owner.ty)
                                    || !matches!(index.ty, Ty::I64 | Ty::U64)
                                {
                                    return Err(
                                        "native record-array index write owner/type mismatch"
                                            .into(),
                                    );
                                }
                                owned_array_words(&owner.ty)?;
                            }
                        }
                        if let Place::Field { local, path } = place {
                            record_field_place(f, *local, path, &value.ty)?;
                        }
                        if let Place::FieldIndex { local, path, index } = place {
                            record_field_index_place(f, *local, path, index, &value.ty)?;
                        }
                        if let Place::Index { index, .. }
                        | Place::DerefIndex { index, .. }
                        | Place::FieldIndex { index, .. } = place
                        {
                            roots.push(index);
                        }
                        roots.push(value);
                    }
                    Statement::Check {
                        kind: rable_mir::CheckKind::Shift,
                        predicate,
                        ..
                    } => {
                        if predicate.ty != Ty::Bool
                            || !matches!(&predicate.kind,
                            ExprKind::Binary(rable_mir::BinOp::Lt,count,width)
                            if count.ty==Ty::U64 && width.ty==Ty::U64
                                && matches!(width.kind,ExprKind::Int(8|16|32|64)))
                        {
                            return Err("invalid native shift check shape".into());
                        }
                        roots.push(predicate);
                    }
                    Statement::Check { predicate, .. } => {
                        if predicate.ty != Ty::Bool {
                            return Err("invalid native check predicate type".into());
                        }
                        roots.push(predicate);
                    }
                }
            }
            match &b.terminator {
                Terminator::Branch { condition, .. } => roots.push(condition),
                Terminator::Return(e) => {
                    if (nominal_aggregate(&f.ret) || nominal_aggregate(&e.ty)) && f.ret != e.ty {
                        return Err("native aggregate return nominal mismatch".into());
                    }
                    roots.push(e);
                }
                _ => {}
            }
        }
        while let Some(e) = roots.pop() {
            budget = budget
                .checked_sub(1)
                .ok_or("native nominal validation expression budget")?;
            register(&e.ty, names, &mut layouts, &mut type_budget, true)?;
            match &e.kind {
                ExprKind::EnumVariant(tag) => {
                    if *tag >= enum_variants(&e.ty)?.len() {
                        return Err("native enum variant index outside declaration".into());
                    }
                }
                ExprKind::Int(_)
                    if matches!(e.ty, Ty::Enum { .. } | Ty::Sum { .. })
                        || record_or_array(&e.ty) =>
                {
                    return Err("native nominal type cannot be constructed from an integer".into());
                }
                ExprKind::Local(n) | ExprKind::Old(n) => {
                    let local = f.locals.get(*n).ok_or("invalid native local expression")?;
                    if (nominal_aggregate(&e.ty) || nominal_aggregate(&local.ty))
                        && e.ty != local.ty
                    {
                        return Err("native aggregate local nominal mismatch".into());
                    }
                }
                ExprKind::Result
                    if (nominal_aggregate(&e.ty) || nominal_aggregate(&f.ret)) && e.ty != f.ret =>
                {
                    return Err("native aggregate result nominal mismatch".into());
                }
                ExprKind::Record(values) => {
                    let fields = record_fields(&e.ty)?;
                    if fields.len() != values.len()
                        || !fields.iter().zip(values).all(|((_, t), v)| *t == v.ty)
                    {
                        return Err("native record constructor field layout/type mismatch".into());
                    }
                    roots.extend(values);
                }
                ExprKind::Field(base, index) => {
                    let (_, _, ty) = record_field(&base.ty, *index)?;
                    if &e.ty != ty {
                        return Err("native record projection nominal/type mismatch".into());
                    }
                    roots.push(base);
                }
                ExprKind::SumVariant { variant, fields } => {
                    let variants = sum_variants(&e.ty)?;
                    let types = &variants
                        .get(*variant)
                        .ok_or("native sum variant index outside declaration")?
                        .1;
                    if types.len() != fields.len()
                        || !types.iter().zip(fields).all(|(t, v)| *t == v.ty)
                    {
                        return Err("native sum constructor payload shape mismatch".into());
                    }
                    roots.extend(fields);
                }
                ExprKind::SumTag(base) => {
                    sum_variants(&base.ty)?;
                    if e.ty != Ty::U64 {
                        return Err("native sum tag must have u64 type".into());
                    }
                    roots.push(base);
                }
                ExprKind::SumField {
                    base,
                    variant,
                    field,
                } => {
                    let (_, _, ty) = sum_field(&base.ty, *variant, *field)?;
                    if *ty != e.ty {
                        return Err("native sum payload type mismatch".into());
                    }
                    roots.push(base);
                }
                ExprKind::SliceIndex {
                    base,
                    start,
                    len,
                    index,
                } => {
                    if !matches!(&base.ty, Ty::Array(element,_) if element.as_ref()==&e.ty && field_scalar(element))
                        || start.ty != Ty::U64
                        || len.ty != Ty::U64
                        || index.ty != Ty::U64
                    {
                        return Err("invalid specification-only slice index layout".into());
                    }
                    roots.extend([base.as_ref(), start.as_ref(), len.as_ref(), index.as_ref()]);
                }
                ExprKind::BorrowSlice { start, len, .. }
                | ExprKind::BorrowSharedSubslice { start, len, .. }
                | ExprKind::BorrowExclusiveSubslice { start, len, .. } => {
                    roots.extend([start.as_ref(), len.as_ref()])
                }
                ExprKind::Binary(
                    rable_mir::BinOp::BitAnd | rable_mir::BinOp::BitOr | rable_mir::BinOp::BitXor,
                    a,
                    b,
                ) => {
                    if !a.ty.is_integer() || b.ty != a.ty || e.ty != a.ty {
                        return Err(
                            "native bitwise operands/result require exact same integer type".into(),
                        );
                    }
                    roots.extend([a.as_ref(), b.as_ref()]);
                }
                ExprKind::Binary(rable_mir::BinOp::Shl | rable_mir::BinOp::Shr, a, b) => {
                    if !a.ty.is_integer() || b.ty != Ty::U64 || e.ty != a.ty {
                        return Err(
                            "native shift requires integer left/result and u64 count".into()
                        );
                    }
                    roots.extend([a.as_ref(), b.as_ref()]);
                }
                ExprKind::Unary(rable_mir::UnOp::BitNot, operand) => {
                    if !operand.ty.is_integer() || e.ty != operand.ty {
                        return Err(
                            "native complement requires exact integer operand/result".into()
                        );
                    }
                    roots.push(operand);
                }
                ExprKind::Binary(op, a, b)
                    if matches!(a.ty, Ty::Sum { .. }) || matches!(b.ty, Ty::Sum { .. }) =>
                {
                    if a.ty != b.ty
                        || e.ty != Ty::Bool
                        || !matches!(op, rable_mir::BinOp::Eq | rable_mir::BinOp::Ne)
                        || !sum_layout(&a.ty)?.scalar_only
                    {
                        return Err(
                            "native sum equality requires identical scalar-only nominal sums"
                                .into(),
                        );
                    }
                    roots.extend([a.as_ref(), b.as_ref()]);
                }
                ExprKind::ValueEq(..) => {
                    return Err(
                        "owned value equality is proof-only; native admission is not implemented"
                            .into(),
                    );
                }
                ExprKind::Binary(_, a, b) if record_or_array(&a.ty) || record_or_array(&b.ty) => {
                    return Err("native whole-record operators are not supported".into());
                }
                ExprKind::Index(base, index)
                    if matches!(base.kind, ExprKind::Field(..))
                        || record_array(&base.ty)
                        || matches!(e.ty, Ty::Record { .. }) =>
                {
                    if !matches!(&base.ty,Ty::Array(element,_) if element.as_ref()==&e.ty && (field_scalar(element) || record_array(&base.ty)))
                        || !matches!(index.ty, Ty::I64 | Ty::U64)
                    {
                        return Err("native array-field index type mismatch".into());
                    }
                    roots.extend([base.as_ref(), index.as_ref()]);
                }
                ExprKind::Len(base)
                    if matches!(base.kind, ExprKind::Field(..)) || record_array(&base.ty) =>
                {
                    if !matches!(&base.ty,Ty::Array(element,_) if field_scalar(element) || record_array(&base.ty))
                        || e.ty != Ty::U64
                    {
                        return Err("native array-field length type mismatch".into());
                    }
                    roots.push(base);
                }
                ExprKind::Binary(_, a, b) | ExprKind::Index(a, b) => {
                    roots.push(a);
                    roots.push(b);
                }
                ExprKind::Unary(_, x)
                | ExprKind::Cast(x)
                | ExprKind::Len(x)
                | ExprKind::Deref(x) => roots.push(x),
                ExprKind::Array(xs) => {
                    if record_array(&e.ty)
                        && !matches!(&e.ty,Ty::Array(element,n) if *n==xs.len() && xs.iter().all(|x| &x.ty==element.as_ref()))
                    {
                        return Err("native record-array literal shape mismatch".into());
                    }
                    roots.extend(xs);
                }
                ExprKind::Quantifier {
                    lower, upper, body, ..
                } => {
                    roots.push(lower);
                    roots.push(upper);
                    roots.push(body);
                }
                ExprKind::Fits { ty, value } => {
                    register(ty, names, &mut layouts, &mut type_budget, true)?;
                    roots.push(value);
                }
                _ => {}
            }
        }
    }
    Ok(())
}

#[cfg(any(test, feature = "legacy-cranelift"))]
struct Graph {
    entry: usize,
    edges: Vec<BTreeSet<usize>>,
    // Callees before callers.
    order: Vec<usize>,
    reachable: BTreeSet<usize>,
}

#[cfg(any(test, feature = "legacy-cranelift"))]
fn graph(p: &Program) -> Result<Graph, String> {
    graph_for_entry(p, entry(p)?, false)
}

#[cfg(any(test, feature = "legacy-cranelift"))]
fn graph_for_entry(
    p: &Program,
    selected: &Function,
    entry_is_private: bool,
) -> Result<Graph, String> {
    let names: BTreeMap<_, _> = p
        .functions
        .iter()
        .enumerate()
        .map(|(i, f)| (f.name.as_str(), i))
        .collect();
    if names.len() != p.functions.len() {
        return Err("duplicate native function".into());
    }
    validate_nominals(p, &names)?;
    shared_ref::validate(p)?;
    let entry = *names
        .get(selected.name.as_str())
        .ok_or("unknown native entry")?;
    let mut edges = vec![BTreeSet::new(); p.functions.len()];
    let mut callers = vec![Vec::new(); p.functions.len()];
    for (i, f) in p.functions.iter().enumerate() {
        let local = |n: usize| f.locals.get(n).ok_or("invalid native local");
        let mut params = BTreeSet::new();
        for n in &f.params {
            local(*n)?;
            if !params.insert(*n) {
                return Err("duplicate native parameter".into());
            }
        }
        for stmt in f.blocks.iter().flat_map(|b| &b.statements) {
            if let Statement::Call {
                dest,
                function,
                args,
            } = stmt
            {
                let j = *names
                    .get(function.as_str())
                    .ok_or("unknown native callee")?;
                let callee = &p.functions[j];
                if (j == entry && !entry_is_private)
                    || callee.name == "main"
                    || !callee.total
                    || aggregate_result_words(&callee.ret).is_err()
                    || args.len() != callee.params.len()
                    || local(*dest)?.ty != callee.ret
                {
                    return Err(format!(
                        "invalid native call from {} to {}",
                        f.name, callee.name
                    ));
                }
                signature_words(callee)?;
                for (arg, n) in args.iter().zip(&callee.params) {
                    argument_words(&arg.ty)?;
                    if callee
                        .locals
                        .get(*n)
                        .is_none_or(|l| l.ty != arg.ty || l.mutable)
                    {
                        return Err("native argument type mismatch".into());
                    }
                }
                if edges[i].insert(j) {
                    callers[j].push(i);
                }
            }
        }
    }
    let mut remaining: Vec<_> = edges.iter().map(BTreeSet::len).collect();
    let mut work: VecDeque<_> = remaining
        .iter()
        .enumerate()
        .filter_map(|(i, &n)| (n == 0).then_some(i))
        .collect();
    let mut order = Vec::new();
    while let Some(i) = work.pop_front() {
        order.push(i);
        for &j in &callers[i] {
            remaining[j] -= 1;
            if remaining[j] == 0 {
                work.push_back(j);
            }
        }
    }
    if order.len() != p.functions.len() {
        return Err("recursive native call graph".into());
    }
    let mut reachable = BTreeSet::new();
    let mut work = vec![entry];
    while let Some(i) = work.pop() {
        if reachable.insert(i) {
            work.extend(&edges[i]);
        }
    }
    for &i in &reachable {
        let f = &p.functions[i];
        for stmt in f.blocks.iter().flat_map(|b| &b.statements) {
            let dest = match stmt {
                Statement::Assign {
                    place:
                        Place::Local(n)
                        | Place::Index { local: n, .. }
                        | Place::Field { local: n, .. }
                        | Place::FieldIndex { local: n, .. },
                    ..
                }
                | Statement::Call { dest: n, .. } => Some(n),
                _ => None,
            };
            if dest.is_some_and(|n| f.params.contains(n)) {
                return Err("cannot assign to native parameter".into());
            }
        }
    }
    Ok(Graph {
        entry,
        edges,
        order,
        reachable,
    })
}

#[cfg(test)]
fn object(f: &Function, proved: impl Fn(u32) -> bool) -> Result<Vec<u8>, String> {
    object_program(
        &Program {
            functions: vec![f.clone()],
        },
        |_, id| proved(id),
    )
}

#[cfg(any(test, feature = "legacy-cranelift"))]
enum NativeTarget {
    Linux,
    Freestanding,
    ScalarFreestanding,
    #[cfg(all(test, target_os = "linux", target_arch = "x86_64"))]
    MiniPathHelpers {
        prepare: usize,
        word: usize,
    },
}
#[cfg(any(test, feature = "legacy-cranelift"))]
impl NativeTarget {
    fn triple(&self) -> &'static str {
        match self {
            Self::Linux => "x86_64-unknown-linux-gnu",
            #[cfg(all(test, target_os = "linux", target_arch = "x86_64"))]
            Self::MiniPathHelpers { .. } => "x86_64-unknown-linux-gnu",
            Self::Freestanding | Self::ScalarFreestanding => "x86_64-unknown-none-elf",
        }
    }
    fn entry_symbol(&self) -> &'static str {
        match self {
            Self::Linux => "rable_main",
            Self::Freestanding => "rable_entry",
            Self::ScalarFreestanding => "rable_entry_scalar",
            #[cfg(all(test, target_os = "linux", target_arch = "x86_64"))]
            Self::MiniPathHelpers { .. } => "rable_mini_path_prepare",
        }
    }
}

#[cfg(test)]
fn object_program(p: &Program, proved: impl Fn(&str, u32) -> bool) -> Result<Vec<u8>, String> {
    object_for_graph(p, graph(p)?, NativeTarget::Linux, proved, |_, _| false)
}

#[cfg(test)]
type FrameObserver<'a> = dyn FnMut(&Function, &ir::Function, &cranelift_codegen::CompiledCode) -> Result<(), String>
    + 'a;

#[cfg(any(test, feature = "legacy-cranelift"))]
fn object_for_graph(
    p: &Program,
    graph: Graph,
    target: NativeTarget,
    proved: impl Fn(&str, u32) -> bool,
    unreachable: impl Fn(&str, usize) -> bool,
) -> Result<Vec<u8>, String> {
    object_for_graph_impl(
        p,
        graph,
        target,
        proved,
        unreachable,
        #[cfg(test)]
        None,
        #[cfg(test)]
        None,
    )
}

// A test-only observation can retain the original CLIF and inspect its
// compiled metadata. Production callers and code emission are unchanged;
// there is no callback or extra IR clone in production builds.
#[cfg(any(test, feature = "legacy-cranelift"))]
fn object_for_graph_impl(
    p: &Program,
    graph: Graph,
    target: NativeTarget,
    proved: impl Fn(&str, u32) -> bool,
    unreachable: impl Fn(&str, usize) -> bool,
    #[cfg(test)] mut observer: Option<&mut FrameObserver<'_>>,
    #[cfg(test)] scalar_companions: Option<&[(usize, String)]>,
) -> Result<Vec<u8>, String> {
    let flags = settings::Flags::new(settings::builder());
    let scalar_wrapper = matches!(target, NativeTarget::ScalarFreestanding);
    #[cfg(test)]
    if scalar_companions.is_some() && !scalar_wrapper {
        return Err("private mixed scalar companion exports require the checked scalar ABI".into());
    }
    if scalar_wrapper
        && (flags.enable_multi_ret_implicit_sret() || flags.enable_llvm_abi_extensions())
    {
        return Err(
            "unsupported external scalar ABI: implicit return pointer or LLVM extensions enabled"
                .into(),
        );
    }
    let isa = isa::lookup_by_name(target.triple())
        .map_err(|e| e.to_string())?
        .finish(flags)
        .map_err(|e| e.to_string())?;
    let mut module = ObjectModule::new(
        ObjectBuilder::new(isa, "rable", default_libcall_names()).map_err(|e| e.to_string())?,
    );
    let mut functions = BTreeMap::new();
    for &i in &graph.reachable {
        let f = &p.functions[i];
        let mut sig = ir::Signature::new(isa::CallConv::SystemV);
        for _ in 0..signature_words(f)? {
            sig.params.push(ir::AbiParam::new(ir::types::I64));
        }
        sig.returns.push(ir::AbiParam::new(ir::types::I64));
        let (symbol, linkage) = match &target {
            #[cfg(all(test, target_os = "linux", target_arch = "x86_64"))]
            NativeTarget::MiniPathHelpers { prepare, word: _ } if i == *prepare => {
                ("rable_mini_path_prepare".to_owned(), Linkage::Export)
            }
            #[cfg(all(test, target_os = "linux", target_arch = "x86_64"))]
            NativeTarget::MiniPathHelpers { prepare: _, word } if i == *word => {
                ("rable_mini_path_word_at".to_owned(), Linkage::Export)
            }
            #[cfg(all(test, target_os = "linux", target_arch = "x86_64"))]
            NativeTarget::MiniPathHelpers { .. } => (format!("rable_fn_{i}"), Linkage::Local),
            _ if i == graph.entry && !scalar_wrapper => {
                (target.entry_symbol().to_owned(), Linkage::Export)
            }
            _ => (format!("rable_fn_{i}"), Linkage::Local),
        };
        let id = module
            .declare_function(&symbol, linkage, &sig)
            .map_err(|e| e.to_string())?;
        functions.insert(i, (id, sig));
    }
    let mut stack_budget = vec![0usize; p.functions.len()];
    for i in graph.order {
        if !graph.reachable.contains(&i) {
            continue;
        }
        let f = &p.functions[i];
        let (id, sig) = &functions[&i];
        let mut context = module.make_context();
        context.func =
            ir::Function::with_name_signature(ir::UserFuncName::user(0, id.as_u32()), sig.clone());
        let refs: BTreeMap<_, _> = graph.edges[i]
            .iter()
            .map(|j| {
                let r = module.declare_func_in_func(functions[j].0, &mut context.func);
                (p.functions[*j].name.as_str(), r)
            })
            .collect();
        let mut fctx = FunctionBuilderContext::new();
        lower::function_with_admission(
            FunctionBuilder::new(&mut context.func, &mut fctx),
            f,
            |check| proved(&f.name, check),
            |block| unreachable(&f.name, block),
            &refs,
        )?;
        #[cfg(test)]
        let before = observer.as_ref().map(|_| context.func.clone());
        context
            .verify(module.isa())
            .map_err(|e| format!("invalid Cranelift IR in {}: {e}", f.name))?;
        module
            .define_function(*id, &mut context)
            .map_err(|e| format!("compiling {}: {e}", f.name))?;
        // Reserve room for machine frame overhead beyond CLIF stack slots.
        // This is a conservative backend resource limit, not a proof of the
        // actual OS-provided stack size.
        let compiled = context.compiled_code().ok_or("missing machine code")?;
        #[cfg(test)]
        if let (Some(observe), Some(before)) = (observer.as_deref_mut(), before.as_ref()) {
            observe(f, before, compiled)?;
        }
        let frame = compiled.frame_size as usize;
        let child = graph.edges[i]
            .iter()
            .map(|j| stack_budget[*j])
            .max()
            .unwrap_or(0);
        stack_budget[i] = frame
            .checked_add(256)
            .and_then(|n| n.checked_add(child))
            .filter(|n| *n <= 2 * 1024 * 1024)
            .ok_or("native call chain exceeds backend stack budget (2 MiB)")?;
    }
    if scalar_wrapper {
        // Keep the verified body local and admit external words only through
        // a distinct, independently typed two-register wrapper.
        let mut emit_wrapper = |index: usize, symbol: &str| -> Result<(), String> {
            let (body, _) = functions
                .get(&index)
                .ok_or("missing verified scalar wrapper body")?;
            let wrapper_frame =
                scalar_entry::emit(&mut module, *body, &p.functions[index], symbol)?;
            wrapper_frame
                .checked_add(256)
                .and_then(|n| n.checked_add(stack_budget[index]))
                .filter(|n| *n <= 2 * 1024 * 1024)
                .ok_or("native scalar entry call chain exceeds backend stack budget (2 MiB)")?;
            Ok(())
        };
        #[cfg(test)]
        match scalar_companions {
            None => emit_wrapper(graph.entry, target.entry_symbol())?,
            Some(exports) => {
                // Private opt-in only: bodies are emitted once for the
                // union closure. Each ordinary root has its own fixed
                // compiler-derived global wrapper and full ABI checks.
                let mut ids = BTreeSet::new();
                let mut names = BTreeSet::new();
                if exports.is_empty() || exports.len() > 8 {
                    return Err("private mixed scalar export catalog exceeds bound".into());
                }
                for (index, symbol) in exports {
                    let global = symbol
                        .strip_prefix("rable_entry_scalar_")
                        .and_then(|n| n.parse::<u16>().ok())
                        .ok_or("noncanonical private mixed scalar export name")?;
                    if symbol != &format!("rable_entry_scalar_{global}")
                        || global >= 64
                        || !graph.reachable.contains(index)
                        || !ids.insert(*index)
                        || !names.insert(symbol.as_str())
                    {
                        return Err(
                            "duplicate or noncanonical private mixed scalar export identity".into(),
                        );
                    }
                    emit_wrapper(*index, symbol)?;
                }
            }
        }
        #[cfg(not(test))]
        emit_wrapper(graph.entry, target.entry_symbol())?;
    }
    module
        .finish()
        .emit()
        .map_err(|e| format!("writing object: {e}"))
}

#[cfg(all(
    any(
        test,
        feature = "legacy-cranelift",
        feature = "own-o0-stream-report-model"
    ),
    target_os = "linux",
    target_arch = "x86_64"
))]
mod private_stream_model_compare;
#[cfg(all(
    any(test, feature = "legacy-cranelift"),
    target_os = "linux",
    target_arch = "x86_64"
))]
mod pure_line_exit;
#[cfg(all(
    any(test, feature = "legacy-cranelift"),
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use pure_line_exit::{
    LineExitArtifactReport, LineReportArtifactReport, StreamReportArtifactReport,
    build_line_report_elf, build_line_stdio_elf, build_stream_report_elf,
};

#[cfg(test)]
mod tests;

#[cfg(all(test, target_os = "linux", target_arch = "x86_64"))]
mod canonical_mixed_native;

#[cfg(all(test, target_os = "linux", target_arch = "x86_64"))]
mod private_stream_fixture;

#[cfg(all(
    any(test, feature = "legacy-cranelift"),
    target_os = "linux",
    target_arch = "x86_64"
))]
mod closed_resource_fixture;
#[cfg(all(
    any(test, feature = "legacy-cranelift"),
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use closed_resource_fixture::build_closed_resource_elf;
#[cfg(all(
    any(test, feature = "legacy-cranelift", feature = "own-o0-resource-model"),
    target_os = "linux",
    target_arch = "x86_64"
))]
mod closed_resource_artifact_report;
#[cfg(all(
    any(test, feature = "legacy-cranelift", feature = "own-o0-resource-model"),
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use closed_resource_artifact_report::ClosedResourceArtifactReport;
#[cfg(all(
    any(test, feature = "legacy-cranelift", feature = "own-o0-resource-model"),
    target_os = "linux",
    target_arch = "x86_64"
))]
mod closed_resource_graph_common;
#[cfg(all(
    any(test, feature = "legacy-cranelift"),
    feature = "own-o0-resource-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use closed_resource_fixture::{
    OwnO0ByteResourceHistory, OwnO0ByteResourceLinkedArtifact, OwnO0ByteResourceModelReport,
    OwnO0ByteResourceOutcome, compile_experimental_own_byte_resource_linked,
    validate_experimental_own_byte_resource_model,
};
#[cfg(all(
    not(any(test, feature = "legacy-cranelift")),
    feature = "own-o0-resource-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use closed_resource_graph_common::{
    OwnO0ByteResourceHistory, OwnO0ByteResourceLinkedArtifact, OwnO0ByteResourceModelReport,
    OwnO0ByteResourceOutcome, compile_experimental_own_byte_resource_linked,
    validate_experimental_own_byte_resource_model,
};

#[cfg(all(
    any(
        test,
        feature = "legacy-cranelift",
        feature = "own-o0-typed-text-model"
    ),
    target_os = "linux",
    target_arch = "x86_64"
))]
mod composed_text_model;
#[cfg(all(
    any(
        test,
        feature = "legacy-cranelift",
        feature = "own-o0-typed-append-model"
    ),
    target_os = "linux",
    target_arch = "x86_64"
))]
mod composed_text_profile;
#[cfg(all(
    feature = "own-o0-typed-append-model",
    not(any(test, feature = "legacy-cranelift")),
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use composed_text_profile::TextArtifactReport;
#[cfg(all(
    feature = "own-o0-typed-append-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::experimental_publish::build_own_text_profile;
#[cfg(all(
    any(
        test,
        feature = "legacy-cranelift",
        feature = "own-o0-typed-vector-model"
    ),
    target_os = "linux",
    target_arch = "x86_64"
))]
mod composed_typed_compare;
#[cfg(all(
    any(
        test,
        feature = "legacy-cranelift",
        feature = "own-o0-scoped-loan-model"
    ),
    target_os = "linux",
    target_arch = "x86_64"
))]
mod scoped_loan_compare;
#[cfg(all(
    any(
        test,
        feature = "legacy-cranelift",
        feature = "own-o0-effects-experimental"
    ),
    target_os = "linux",
    target_arch = "x86_64"
))]
mod typed_descriptor_common;
#[cfg(all(
    any(
        test,
        feature = "legacy-cranelift",
        feature = "own-o0-typed-sequence-profile-model"
    ),
    target_os = "linux",
    target_arch = "x86_64"
))]
mod typed_graph_common;
#[cfg(all(
    any(
        test,
        feature = "legacy-cranelift",
        feature = "own-o0-typed-sequence-profile-model"
    ),
    target_os = "linux",
    target_arch = "x86_64"
))]
mod typed_graph_compare;
#[cfg(all(
    any(test, feature = "legacy-cranelift"),
    target_os = "linux",
    target_arch = "x86_64"
))]
mod typed_sequence;
#[cfg(all(
    any(test, feature = "legacy-cranelift"),
    target_os = "linux",
    target_arch = "x86_64"
))]
mod typed_sequence_kernel;
#[cfg(all(
    any(test, feature = "legacy-cranelift"),
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use typed_sequence::{TypedSequenceArtifactReport, build_typed_sequence_elf};
#[cfg(all(
    any(test, feature = "legacy-cranelift"),
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use typed_sequence_kernel::build_composed_mixed_mutation_elf;
#[cfg(all(
    any(test, feature = "legacy-cranelift"),
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use typed_sequence_kernel::build_scoped_loan_elf;
#[cfg(all(
    any(test, feature = "legacy-cranelift", feature = "own-o0-scoped-profile"),
    target_os = "linux",
    target_arch = "x86_64"
))]
mod scoped_loan_profile;
#[cfg(all(
    feature = "own-o0-scoped-profile",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::experimental_publish::build_own_scoped_loan_profile;
#[cfg(all(
    any(test, feature = "legacy-cranelift", feature = "own-o0-scoped-profile"),
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use scoped_loan_profile::ScopedLoanArtifactReport;
#[cfg(all(
    any(test, feature = "legacy-cranelift"),
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use typed_sequence_kernel::{TextArtifactReport, build_text_elf};
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod composed_mutation_profile;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub use composed_mutation_profile::composed_mixed_mutation_profile;

#[cfg(all(
    any(
        test,
        feature = "legacy-cranelift",
        feature = "own-o0-effects-experimental"
    ),
    target_os = "linux",
    target_arch = "x86_64"
))]
mod typed_mutation_common;
#[cfg(all(
    any(
        test,
        feature = "legacy-cranelift",
        feature = "own-o0-typed-mutation-model"
    ),
    target_os = "linux",
    target_arch = "x86_64"
))]
// The one-frame comparator is also used by the opted-in original profile.
#[cfg_attr(
    not(any(
        test,
        feature = "legacy-cranelift",
        feature = "own-o0-typed-sequence-profile-model"
    )),
    allow(dead_code, reason = "one-frame original profile model is not enabled")
)]
mod typed_mutation_compare;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod typed_mutation_profile;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub use typed_mutation_profile::typed_mutation_profile;
#[cfg(all(
    any(test, feature = "legacy-cranelift"),
    target_os = "linux",
    target_arch = "x86_64"
))]
mod typed_mutation_fixture;
#[cfg(all(
    any(test, feature = "legacy-cranelift"),
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use typed_mutation_fixture::{
    MixedMutationArtifactReport, TypedMutationArtifactReport, build_mixed_mutation_elf,
    build_typed_mutation_elf,
};
#[cfg(all(
    any(
        test,
        feature = "legacy-cranelift",
        feature = "own-o0-legacy-map-seams"
    ),
    target_os = "linux",
    target_arch = "x86_64"
))]
#[cfg_attr(
    not(any(test, feature = "legacy-cranelift")),
    allow(
        dead_code,
        reason = "neutral legacy Map seam staged before its own caller"
    )
)]
mod heap_map_compare;
#[cfg(all(
    any(test, feature = "legacy-cranelift"),
    target_os = "linux",
    target_arch = "x86_64"
))]
mod heap_map_gate;
#[cfg(all(
    any(test, feature = "legacy-cranelift"),
    target_os = "linux",
    target_arch = "x86_64"
))]
mod heap_set_gate;
#[cfg(all(
    any(test, feature = "legacy-cranelift"),
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use heap_set_gate::{HeapSetArtifactReport, build_heap_set_elf};
#[cfg(all(
    any(test, feature = "legacy-cranelift"),
    target_os = "linux",
    target_arch = "x86_64"
))]
mod typed_heap_map_gate;
#[cfg(all(
    any(
        test,
        feature = "legacy-cranelift",
        feature = "own-o0-typed-heap-map-model"
    ),
    target_os = "linux",
    target_arch = "x86_64"
))]
mod typed_map_compare;
#[cfg(all(
    any(test, feature = "legacy-cranelift"),
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use heap_map_gate::build_heap_map_elf;
#[cfg(all(
    any(
        test,
        feature = "legacy-cranelift",
        feature = "own-o0-heap-map-profile"
    ),
    target_os = "linux",
    target_arch = "x86_64"
))]
mod heap_map_profile_report;
#[cfg(all(
    any(
        test,
        feature = "legacy-cranelift",
        feature = "own-o0-heap-map-profile"
    ),
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use heap_map_profile_report::HeapMapArtifactReport;
#[cfg(all(
    any(
        test,
        feature = "legacy-cranelift",
        feature = "own-o0-heap-map-profile",
        feature = "own-o0-scoped-profile"
    ),
    target_os = "linux",
    target_arch = "x86_64"
))]
mod typed_profile_destination;
#[cfg(all(
    feature = "own-o0-heap-map-profile",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::experimental_publish::build_own_heap_map_profile;
#[cfg(all(test, target_os = "linux", target_arch = "x86_64"))]
mod typed_sample_fixture;

#[cfg(all(
    any(
        test,
        feature = "legacy-cranelift",
        feature = "own-o0-effects-experimental"
    ),
    target_os = "linux",
    target_arch = "x86_64"
))]
mod buffer_link;
#[cfg(all(
    any(test, feature = "legacy-cranelift"),
    target_os = "linux",
    target_arch = "x86_64"
))]
mod byte_buffer;
#[cfg(all(
    any(test, feature = "legacy-cranelift", feature = "own-o0-file-fold-model"),
    target_os = "linux",
    target_arch = "x86_64"
))]
mod file_fold_compare;
#[cfg(all(
    any(test, feature = "legacy-cranelift", feature = "own-o0-file-fold-model"),
    target_os = "linux",
    target_arch = "x86_64"
))]
mod file_fold_report_compare;
#[cfg(all(
    feature = "own-o0-file-fold-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::file_fold_linked::{
    OwnO0FileFoldModelReport, validate_experimental_own_file_fold_model,
    validate_experimental_own_file_report_model,
};
#[cfg(all(
    any(test, feature = "legacy-cranelift", feature = "own-o0-prefix-model"),
    target_os = "linux",
    target_arch = "x86_64"
))]
mod file_prefix_common;
#[cfg(all(
    any(test, feature = "legacy-cranelift", feature = "own-o0-prefix-model"),
    target_os = "linux",
    target_arch = "x86_64"
))]
mod file_prefix_compare;
#[cfg(all(
    any(test, feature = "legacy-cranelift", feature = "own-o0-prefix-model"),
    target_os = "linux",
    target_arch = "x86_64"
))]
mod file_prefix_corpus;
#[cfg(all(
    any(test, feature = "legacy-cranelift"),
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use byte_buffer::{
    FileFoldArtifactReport, FileFoldReportArtifact, FilePrefixArtifactReport, build_file_fold_elf,
    build_file_prefix_elf, build_file_report_elf,
};
#[cfg(all(
    feature = "own-o0-prefix-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use o0::implicit_file_runtime_binding::OwnO0FilePrefixRuntimeCorrespondence;
// The normal own Prefix producer does not live under legacy byte-buffer
// lowering. Unit tests use the same source file, once, at its original
// namespace so the exact model and opt-in physical test gates stay stable.
#[cfg(all(
    not(test),
    feature = "own-o0-prefix-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
#[path = "byte_buffer/file_prefix_own_model.rs"]
mod file_prefix_own_model;
#[cfg(all(
    test,
    feature = "own-o0-prefix-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use byte_buffer::{
    OwnO0FilePrefixLinkedArtifact, OwnO0FilePrefixModelReport,
    compile_experimental_own_file_prefix_linked, verify_experimental_own_file_prefix_model,
};
#[cfg(all(
    not(test),
    feature = "own-o0-prefix-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use file_prefix_own_model::{
    OwnO0FilePrefixLinkedArtifact, OwnO0FilePrefixModelReport,
    compile_experimental_own_file_prefix_linked, verify_experimental_own_file_prefix_model,
};
#[cfg(all(
    any(
        test,
        feature = "legacy-cranelift",
        feature = "own-o0-line-model",
        feature = "own-o0-scalar-stream-model"
    ),
    target_os = "linux",
    target_arch = "x86_64"
))]
mod io_link;
#[cfg(all(
    any(test, feature = "legacy-cranelift", feature = "own-o0-line-model"),
    target_os = "linux",
    target_arch = "x86_64"
))]
mod native_helper_symbol;
#[cfg(all(
    any(test, feature = "legacy-cranelift"),
    target_os = "linux",
    target_arch = "x86_64"
))]
mod pure_byte_io;
#[cfg(all(
    any(test, feature = "legacy-cranelift"),
    target_os = "linux",
    target_arch = "x86_64"
))]
pub use pure_byte_io::{PureByteIoArtifactReport, build_pure_byte_stdio_elf};

/// Emit one independently admitted closed entry as a freestanding x86-64
/// ELF relocatable object. No process wrapper, linker, or runtime is added.
/// The output is installed atomically and never clobbers an existing path.
#[cfg(any(test, feature = "legacy-cranelift"))]
pub fn emit_freestanding_object(
    program: &VerifiedProgram,
    entry: &str,
    output: &Path,
) -> Result<(), String> {
    let p = program.program();
    let selected = rable_mir::freestanding_entry(p, entry)?;
    let bytes = object_for_graph(
        p,
        graph_for_entry(p, selected, false)?,
        NativeTarget::Freestanding,
        |name, id| program.check_proved(name, id),
        |name, block| program.block_unreachable(name, block),
    )?;
    freestanding::validate(&bytes)?;
    freestanding::publish(&bytes, output)
}

/// Emit the separate checked external scalar System V ABI as a freestanding
/// ELF64 relocatable object. Only full-width scalar transport is exposed.
/// On success the two return words are status 0 and the canonical result;
/// invalid input returns status 1 and zero without entering the verified body.
/// No process wrapper, external pointers, linker or runtime are introduced.
#[cfg(any(test, feature = "legacy-cranelift"))]
pub fn build_scalar_object(
    program: &VerifiedProgram,
    entry: &str,
    output: &Path,
) -> Result<(), String> {
    let p = program.program();
    let selected = rable_mir::freestanding_scalar_entry(p, entry)?;
    let bytes = object_for_graph(
        p,
        graph_for_entry(p, selected, true)?,
        NativeTarget::ScalarFreestanding,
        |name, id| program.check_proved(name, id),
        |name, block| program.block_unreachable(name, block),
    )?;
    freestanding::validate_scalar(&bytes)?;
    freestanding::publish(&bytes, output)
}

/// Emit a statically linked Linux executable from the distinct closed
/// byte-buffer admission token. No general MIR or raw CFG is accepted here.
/// Requires the pinned Rust target compiler to build the private runtime.
#[cfg(any(test, feature = "legacy-cranelift"))]
pub fn emit_byte_buffer_elf(
    verified: &rable_logic::VerifiedByteBuffer,
    output: &Path,
) -> Result<(), String> {
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        byte_buffer::emit(verified, output)
    }
    #[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
    {
        let _ = (verified, output);
        Err("byte-buffer native emission requires a Linux x86-64 host".into())
    }
}

/// Emit the separately admitted, closed read-only file resource profile.
/// No ordinary byte-buffer token or raw CFG can enable the hosted file ABI.
#[cfg(any(test, feature = "legacy-cranelift"))]
pub fn emit_file_buffer_elf(
    verified: &rable_logic::VerifiedFileBuffer,
    output: &Path,
) -> Result<(), String> {
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        byte_buffer::emit_file(verified, output)
    }
    #[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
    {
        let _ = (verified, output);
        Err("file-buffer native emission requires a Linux x86-64 host".into())
    }
}
/// Emit the independently admitted canonical bounded stream loop with a
/// real native back edge. Requires Linux x86-64 and the private scalar
/// byte-buffer/I/O support objects. No raw or ordinary acyclic CFG token
/// can enter this separate backend.
#[cfg(any(test, feature = "legacy-cranelift"))]
pub fn emit_stream_loop_elf(
    verified: &rable_logic::VerifiedStreamLoop,
    output: &Path,
) -> Result<(), String> {
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        byte_buffer::emit_stream(verified, output)
    }
    #[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
    {
        let _ = (verified, output);
        Err("stream-loop native emission requires a Linux x86-64 host".into())
    }
}

/// Emit the separately verified canonical bounded bulk stream loop.
/// Only the exact checked bulk-loop token can enter this native backend;
/// no general MIR or scalar-loop admission token is accepted.
#[cfg(any(test, feature = "legacy-cranelift"))]
pub fn emit_bulk_stream_loop_elf(
    verified: &rable_logic::VerifiedBulkStreamLoop,
    output: &Path,
) -> Result<(), String> {
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        byte_buffer::emit_bulk_stream(verified, output)
    }
    #[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
    {
        let _ = (verified, output);
        Err("bulk-stream-loop native emission requires a Linux x86-64 host".into())
    }
}

#[cfg(test)]
mod ghost_value_equality_tests {
    use super::*;

    #[test]
    fn nominal_native_validation_refuses_ghost_value_equality() {
        let source = "struct Cell{v:u8} #[total] fn same(a:Cell)->Cell ensures{result==old(a)}{return a;} fn main()->u8{return 0;}";
        let program = rable_mir::lower(&rable_syntax::parse(source).unwrap()).unwrap();
        let names = program
            .functions
            .iter()
            .enumerate()
            .map(|(i, f)| (f.name.as_str(), i))
            .collect();
        assert_eq!(
            validate_nominals(&program, &names).unwrap_err(),
            "owned value equality is proof-only; native admission is not implemented"
        );
    }
}
