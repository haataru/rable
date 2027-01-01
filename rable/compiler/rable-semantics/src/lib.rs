//! An executable small-step CFG semantics. See SEMANTICS.md for the model's boundaries.
pub mod bounded_file_fold_reference;
pub mod bounded_file_report_reference;
pub mod bounded_line_reference;
pub mod bounded_multi_line_reference;
pub mod bounded_report_write;
pub mod bulk_stream_reference;
pub mod byte_buffer_cfg;
pub mod byte_vec;
pub mod declared_read_path_reference;
pub mod dynamic_map_reference;
mod file_cfg;
pub mod file_prefix_reference;
pub mod file_reference;
pub mod file_validator_reference;
pub mod heap_map_comparison;
pub mod heap_map_reference;
pub mod heap_set_comparison;
pub mod heap_set_footprint;
mod machine;
pub mod map_iterator_comparison;
pub mod map_iterator_footprint;
pub mod memory_model;
mod observation;
pub mod owned_sequence_reference;
pub mod path_file_report_reference;
pub mod pure_byte_io;
pub mod resource_descriptors;
pub mod resource_plan_reference;
pub mod resource_reference;
pub mod stream_loop_reference;
pub mod text_append_reference;
mod transport;
pub mod typed_heap_map_bridge;
pub mod typed_heap_map_observation;
pub mod typed_map_reference;
pub use observation::{compare_linux_exit, compare_model_return, expected_linux_exit};
pub use rable_x86_model::model_closed_mini_target_elf;
#[doc(hidden)]
pub use rable_x86_model::path_image_transport;
pub use rable_x86_model::{
    BulkResponseKind, BulkStdin, BulkStreamPolicy, ClosedStreamFixtureFrame,
    ClosedStreamFixtureObservation, ElfBulkStreamObservation, OwnRepeatedStreamObservation,
    OwnStreamCutpoint, RepeatedStreamFixtureFrame, RepeatedStreamFixtureObservation,
    RepeatedStreamLineObservation, RepeatedStreamModelError, RepeatedStreamStop,
    StreamFixtureScalar, StreamFixtureStepObservation, model_closed_stream_fixture_elf,
    model_linux_bulk_stream_elf, model_repeated_own_stream_copy_elf,
    model_repeated_own_stream_copy_elf_at_cutpoint, model_repeated_stream_fixture_elf,
    model_repeated_stream_fixture_elf_checked,
};
pub use rable_x86_model::{
    CanonicalMixedMissingResponse, CanonicalMixedResourceObservation, CanonicalMixedResourcePlan,
    CanonicalMixedResourceRun, CanonicalNestedMissingResponse, CanonicalNestedPureObservation,
    CanonicalNestedPureSite, CanonicalNestedReserveSite, CanonicalNestedResourceObservation,
    CanonicalNestedResourcePlan, CanonicalNestedResourceReturnObservation,
    CanonicalNestedResourceReturnSite, CanonicalNestedResourceRun, CanonicalNestedRole,
    MixedPureCallObservation, MixedPureCallSite, MixedPureFunction, MixedPureNestedObservation,
    MixedReserveSite, model_closed_canonical_nested_resource_elf_checked,
    model_closed_canonical_resource_elf_checked,
};
pub use rable_x86_model::{
    ComposedMutationBoundary, ComposedMutationFixtureFrame, ComposedMutationFixturePlan,
    ComposedMutationObservation, ResourceFixtureAllocation, ResourceFixtureArgument,
    ResourceFixtureEvent, ResourceFixtureFrame, ResourceFixtureFunction,
    ResourceFixtureObservation, ResourceFixturePrimitive, ResourceFixtureRole, ResourceFixtureSite,
    ResourceFixtureSnapshot, ResourceFixtureTarget, ResourceFixtureValue, ResourceGraphEvent,
    ResourceGraphFrame, ResourceGraphObservation, ResourceGraphResult, ResourceGraphReturnOrigin,
    ResourceGraphSite, ResourceGraphTarget, ResourceGraphValue, TypedGraphFixtureFrame,
    TypedGraphFixtureObservation, TypedGraphShape, TypedMutationBoundary, TypedMutationCallGuard,
    TypedMutationCallSite, TypedMutationExitKind, TypedMutationExitOperation,
    TypedMutationExitSite, TypedMutationFixtureFrame, TypedMutationMarkerOutcome,
    TypedMutationMarkerSite, TypedMutationObservation, TypedMutationPrimitive,
    TypedMutationPrimitiveObservation, TypedMutationProfile, TypedMutationSite,
    TypedSampleBoundary, TypedSampleCallSite, TypedSampleCopy, TypedSampleCopyObservation,
    TypedSampleFixtureFrame, TypedSampleFixtureObservation, TypedSampleMarker, TypedSampleOwner,
    TypedSampleOwnerBinding, TypedSamplePrimitiveObservation, model_closed_composed_mutation_elf,
    model_closed_resource_fixture_elf, model_closed_resource_graph_elf,
    model_closed_typed_graph_elf, model_closed_typed_mutation_elf,
    model_closed_typed_sample_fixture_elf,
};
pub use rable_x86_model::{
    ComposedTypedAbi, ComposedTypedBoundary, ComposedTypedCallSite, ComposedTypedCopyBinding,
    ComposedTypedEvent, ComposedTypedFixtureFrame, ComposedTypedFixturePlan,
    ComposedTypedMarkerSite, ComposedTypedObservation, ComposedTypedOwnerBinding,
    ComposedTypedPhase, ComposedTypedPrimitiveObservation, PairMachineAbi, PairMachineBinding,
    PairMachineBoundary, PairMachineCallSite, PairMachineEdge, PairMachineFrame, PairMachineHolder,
    PairMachineObservation, PairMachinePlan, PairMachineReturn, ScopedMachineAccess,
    ScopedMachineBinding, ScopedMachineBoundary, ScopedMachineEdge, ScopedMachineHelper,
    ScopedMachineObservation, model_closed_composed_typed_elf, model_closed_scoped_pair_elf,
    model_closed_scoped_typed_elf,
};
#[doc(hidden)]
pub use rable_x86_model::{
    CopyCallModelFrame, CopyCallModelObservation, CopyCallModelPlan, CopyCallModelSite,
    CopyCheckpoint, OrdinaryCopyEvent, OrdinaryCopyFrame, OrdinaryCopyObservation,
    OrdinaryCopyPlan, OrdinaryCopyProbe, OrdinaryCopyResult, OrdinaryCopySite,
    OrdinaryStackCopyObservation, OrdinaryStackWord, check_selected_copy_wrapper,
    model_ordinary_register_copy_elf, model_ordinary_stack32_copy_elf,
    model_selected_copy_calls_elf,
};
pub use rable_x86_model::{
    DescriptorEvent, DescriptorRole, ElfFileObservation, ElfFileValidatorObservation,
    FileClosePolicy, FileOpenObservation, FileOpenOutcome, FileOpenPolicy, FilePolicy,
    FileReadObservation, FileReadPolicy, FileValidatorPolicy, FileValidatorRead,
    FileValidatorReadObservation, FileValidatorReadRole, FileValidatorResponseKind, OpenFailure,
    model_closed_file_validator_elf, model_linux_file_elf,
};
pub use rable_x86_model::{
    ElfFilePrefixCompositeObservation, FilePrefixAllocationObservation, FilePrefixAllocationRole,
    FilePrefixCallObservation, FilePrefixCompositePolicy, model_closed_file_prefix_composite_elf,
};
pub use rable_x86_model::{
    ElfObservation, ElfPureByteStdioObservation, ElfStdioObservation, ElfStreamObservation, Stdin,
    StdioPolicy, Stdout, StreamPolicy, model_linux_byte_buffer_elf, model_linux_elf,
    model_linux_pure_byte_stdio_elf, model_linux_stdio_elf, model_linux_stream_elf,
};
pub use rable_x86_model::{
    ElfPureLineReportObservation, LineReportMissing, ReportHelperCallObservation,
    ReportWriteCompletion, ReportWriteObservation, ReportWriteReply,
    model_linux_pure_line_report_elf, model_missing_line_report_reply,
};
pub use rable_x86_model::{
    ElfPureLineStdioObservation, LineHelperCallObservation, model_linux_pure_line_stdio_elf,
};
pub use rable_x86_model::{
    FileFoldFrame, FileFoldObservation, FileFoldReportFrame, FileFoldReportObservation,
    FileFoldStep, FoldCopyActivity, FoldCopyBlock, FoldCopyBranch, FoldCopyCall, FoldCopyEdge,
    FoldCopyEdgeKind, FoldCopyEvent, FoldCopyFrame, FoldCopyId, FoldCopyNamespace, FoldCopyOrigin,
    FoldCopyResult, FoldCopyRoot, FoldCopyStats, OwnFoldCopyObservation, OwnFoldCopyPlan,
    OwnFoldCopyReportObservation, StackedCopyCall, StackedCopyIngress, StackedCopyInstall,
    StackedCopyPlan, decode_fold_copy_branches, model_closed_file_fold_elf,
    model_closed_file_fold_report_elf, model_closed_own_fold_copy_elf,
    model_closed_own_fold_copy_report_elf, model_closed_own_stacked_fold_copy_elf,
    model_closed_own_stacked_fold_copy_report_elf,
};
pub use rable_x86_model::{
    HeapMapEvent, HeapMapIteratorCursor, HeapMapIteratorMissingResponse, HeapMapIteratorModelRun,
    HeapMapIteratorObservation, HeapMapIteratorOperation, HeapMapIteratorOperationObservation,
    HeapMapIteratorPlan, HeapMapIteratorScalarKind, HeapMapIteratorSite, HeapMapMapping,
    HeapMapMarker, HeapMapMissingResponse, HeapMapMode, HeapMapModelRun, HeapMapObservation,
    HeapMapOperation, HeapMapOperationObservation, HeapMapPlan, HeapMapSite, HeapMapTableState,
    HeapMapTier, HeapSetKeyKind, HeapSetPlan, model_closed_heap_map_elf,
    model_closed_heap_map_elf_checked, model_closed_heap_map_elf_tier,
    model_closed_heap_map_elf_tier_checked, model_closed_heap_map_iterator_elf_checked,
    model_closed_heap_set_elf_checked,
};
pub use rable_x86_model::{
    MiniCompilerObservation, MiniCompilerPlan, model_closed_mini_compiler_elf,
};
pub use rable_x86_model::{
    OwnByteCallback, OwnByteStdioObservation, model_own_byte_stdio_callback,
};
#[doc(hidden)]
pub use rable_x86_model::{
    PathImageAllocationObservation, PathImageBufferRole, PathImageMachineObservation,
    model_closed_path_image_elf,
};
pub use rable_x86_model::{
    PathImageBufferStateRange, PathImageMachineCall, PathImageMachineCatalog,
    PathImageMachineOrigin, PathImageMachinePlan, PathImageMachineRange, PathImageSyscallSite,
    PathImageTailTransfer, PathRuntimeEffectRole, authenticate_path_image_machine_catalog,
};
pub use rable_x86_model::{
    PathPairClassification, PathPairStartObservation, model_closed_path_pair_start,
};
pub use rable_x86_model::{
    TextAppendAllocation, TextAppendCallSite, TextAppendLinkedSite, TextAppendObservation,
    TextAppendRoute, TextTypedAbi, TextTypedAppendDecodedObservation, TextTypedAppendFixturePlan,
    TextTypedBoundary, TextTypedConversion, TextTypedConversionSite, TextTypedEvent,
    TextTypedFixtureFrame, TextTypedFixturePlan, TextTypedFlavor, TextTypedMarkerSite,
    TextTypedObservation, TextTypedOwner, TextTypedOwnerBinding, TextTypedPhase,
    TextTypedPrimitiveObservation, TextTypedUtf8CallSite, TextTypedUtf8Observation,
    model_closed_text_append_elf, model_closed_text_typed_elf,
};
pub use transport::{ScalarObservation, execute_scalar_entry};

#[doc(hidden)]
pub use machine::SelectedCopySourceEvent;
#[doc(hidden)]
pub use machine::{
    RankedCopyEdgeKind, RankedCopyEdgeVisit, RankedCopyFunctionScope, RankedCopyGraph,
    RankedCopyRankVisit, RankedCopyScope, RankedCopySourceEdge, RankedCopyTrace,
};
use rable_mir::Program;
#[doc(hidden)]
pub fn trace_selected_copy(
    program: &Program,
    entry: &str,
    args: &[Value],
    fuel: u64,
) -> Result<(Value, Vec<SelectedCopySourceEvent>), String> {
    machine::run_selected_copy_trace(program, entry, args, fuel)
        .map_err(|why| format!("selected Copy original source trace: {why:?}"))
}

/// Independent source chronology, with a separate direct nominal scalar-sum
/// and unit-enum policy. No actual machine, emitted words or ABI admission.
#[doc(hidden)]
pub fn trace_selected_nominal_copy(
    program: &Program,
    entry: &str,
    args: &[Value],
    fuel: u64,
) -> Result<(Value, Vec<SelectedCopySourceEvent>), String> {
    machine::run_selected_nominal_copy_trace(program, entry, args, fuel)
        .map_err(|why| format!("selected nominal Copy original source trace: {why:?}"))
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    I8(i8),
    I16(i16),
    I32(i32),
    I64(i64),
    U8(u8),
    U16(u16),
    U32(u32),
    U64(u64),
    Bool(bool),
    Unit,
    Array(Vec<Value>),
    /// Abstract read-only array referent; never a host address.
    SharedArray(Vec<Value>),
    /// Abstract read-only dynamic view with exactly its active elements.
    SharedSlice(Vec<Value>),
    /// Abstract exclusively borrowed dynamic view, exactly its active elements.
    ExclusiveSlice(Vec<Value>),
    /// Abstract exclusively borrowed array referent; never a host address.
    ExclusiveArray(Vec<Value>),
    Enum {
        name: String,
        variant: String,
    },
    Sum {
        name: String,
        variant: String,
        fields: Vec<Value>,
    },
    Record {
        name: String,
        fields: Vec<Value>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    Returned(Value),
    Trapped(String),
    StepLimit,
}

/// Execute an entry with typed *values*, never host pointers. Fuel exhaustion is
/// inconclusive, and never an observed return or evidence of nontermination.
pub fn execute(program: &Program, entry: &str, args: &[Value], fuel: u64) -> Outcome {
    match machine::execute(program, entry, args, fuel) {
        Ok(v) => Outcome::Returned(v),
        Err(machine::Stop::Limit) => Outcome::StepLimit,
        Err(machine::Stop::Trap(reason)) => Outcome::Trapped(reason),
    }
}

/// Concrete observation of a successful ordinary MIR invocation, including the
/// exact consumed interpreter steps. No result or usable remaining budget is
/// reported for a trap or incomplete invocation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MeteredOutcome {
    Returned { value: Value, used_fuel: u64 },
    Trapped(String),
    StepLimit,
}

pub fn execute_metered(
    program: &Program,
    entry: &str,
    args: &[Value],
    fuel: u64,
) -> MeteredOutcome {
    match machine::execute_metered(program, entry, args, fuel) {
        Ok((value, used_fuel)) => MeteredOutcome::Returned { value, used_fuel },
        Err(machine::Stop::Limit) => MeteredOutcome::StepLimit,
        Err(machine::Stop::Trap(reason)) => MeteredOutcome::Trapped(reason),
    }
}

#[doc(hidden)]
pub use rable_x86_model::capture_canonical_mixed_result_store;

#[doc(hidden)]
pub use rable_x86_model::{
    O0CallEvent, O0CallSiteId, O0MachineCall, O0MachineFunction, O0MachineObservation,
    O0MachinePlan, O0WordKind, model_closed_o0_calls_elf,
};
/// Concrete trace of the exact existing ordinary interpreter. Success only
/// after all invocations, source checks and destination writes complete.
#[doc(hidden)]
pub fn execute_closed_o0_calls(
    program: &Program,
    fuel: u64,
) -> Result<(Value, Vec<O0CallEvent>), String> {
    machine::execute_closed_o0_calls(program, fuel)
        .map_err(|e| format!("O0 source trace incomplete: {e:?}"))
}

#[doc(hidden)]
pub use rable_x86_model::{
    WidthCompare, WidthGuardKind, WidthGuardPlan, WidthGuardRegion, check_closed_o0_width_guards,
    check_selected_o0_width_guards,
};

#[doc(hidden)]
pub use rable_x86_model::{
    O0LoopEdge, O0LoopEdgeKind, O0LoopEvent, O0LoopMachinePlan, O0LoopObservation,
    model_closed_o0_loop_elf,
};
/// Private successful root source CFG trace, on the ordinary interpreter.
#[doc(hidden)]
pub fn execute_closed_o0_loop(
    program: &Program,
    fuel: u64,
) -> Result<(Value, Vec<O0LoopEvent>), String> {
    machine::execute_closed_o0_loop(program, fuel)
        .map_err(|why| format!("O0 source loop trace incomplete: {why:?}"))
}

/// Concrete trace of the original selected freestanding entry, preserving
/// original function/site identities. Model-only, no execution of an ELF.
#[doc(hidden)]
pub fn execute_selected_o0_calls(
    program: &Program,
    entry: &str,
    fuel: u64,
) -> Result<(Value, Vec<O0CallEvent>), String> {
    rable_mir::freestanding_entry(program, entry)?;
    machine::execute_selected_o0_calls(program, entry, fuel)
        .map_err(|e| format!("O0 source trace incomplete: {e:?}"))
}

/// Opt-in ordinary source trace for closed private Copy staging. Nominal
/// values and uninitialized roots are retained, never flattened by emitter.
#[doc(hidden)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CopySourceSite {
    Assign { block: usize, statement: usize },
    Branch { block: usize },
    Return { block: usize },
}
#[doc(hidden)]
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CopySourceEvent {
    Enter(usize),
    Stage {
        site: CopySourceSite,
        before: Vec<Option<Value>>,
        rhs: Value,
        after: Vec<Option<Value>>,
    },
}
#[doc(hidden)]
pub fn execute_closed_o0_copy(
    program: &Program,
    fuel: u64,
) -> Result<(Value, Vec<CopySourceEvent>), String> {
    machine::execute_closed_o0_copy(program, fuel)
        .map_err(|why| format!("Copy source trace incomplete: {why:?}"))
}

#[doc(hidden)]
pub use rable_x86_model::{
    CopyMachineBlock, CopyMachineEvent, CopyMachineFill, CopyMachineFillKind,
    CopyMachineObservation, CopyMachinePlan, CopyMachineStage, CopyMachineTail,
    model_closed_o0_copy_elf,
};

#[doc(hidden)]
pub use rable_x86_model::{
    CopyDynamicArm, CopyDynamicStage, CopySumGuard, model_closed_o0_dynamic_copy_elf,
    model_closed_o0_sum_copy_elf,
};

/// Opt-in finite-width direct source trace; old scalar route stays narrow.
#[doc(hidden)]
pub fn execute_closed_o0_wide_calls(
    program: &Program,
    fuel: u64,
) -> Result<(Value, Vec<O0CallEvent>), String> {
    machine::execute_closed_o0_wide_calls(program, fuel)
        .map_err(|why| format!("O0 wide source trace incomplete: {why:?}"))
}

/// Explicit ordinary 32-word direct-call source trace, rooted at original main.
#[doc(hidden)]
pub fn execute_closed_o0_stack32_calls(
    program: &Program,
    fuel: u64,
) -> Result<(Value, Vec<O0CallEvent>), String> {
    machine::execute_closed_o0_stack32_calls(program, fuel)
        .map_err(|why| format!("O0 closed stack32 source trace incomplete: {why:?}"))
}
/// Original selected parameterless wide call trace, with source IDs rather
/// than a manufactured main. Ordinary closed source route unchanged.
#[doc(hidden)]
pub fn execute_selected_o0_wide_calls(
    program: &Program,
    entry: &str,
    fuel: u64,
) -> Result<(Value, Vec<O0CallEvent>), String> {
    rable_mir::freestanding_entry(program, entry)?;
    machine::execute_selected_o0_wide_calls(program, entry, fuel)
        .map_err(|why| format!("O0 selected wide source trace incomplete: {why:?}"))
}
#[doc(hidden)]
pub fn execute_selected_o0_stack8_calls(
    program: &Program,
    entry: &str,
    fuel: u64,
) -> Result<(Value, Vec<O0CallEvent>), String> {
    rable_mir::freestanding_entry(program, entry)?;
    machine::execute_selected_o0_stack8_calls(program, entry, fuel)
        .map_err(|why| format!("O0 selected stack8 source trace incomplete: {why:?}"))
}
#[doc(hidden)]
pub fn execute_selected_o0_stack32_calls(
    program: &Program,
    entry: &str,
    fuel: u64,
) -> Result<(Value, Vec<O0CallEvent>), String> {
    rable_mir::freestanding_entry(program, entry)?;
    machine::execute_selected_o0_stack32_calls(program, entry, fuel)
        .map_err(|why| format!("O0 selected stack32 source trace incomplete: {why:?}"))
}
#[doc(hidden)]
pub use rable_x86_model::{
    WideCallFunction, WideCallTail, model_closed_o0_stack32_calls_elf,
    model_closed_o0_wide_calls_elf, model_selected_o0_stack8_calls_elf,
    model_selected_o0_stack32_calls_elf, model_selected_o0_wide_calls_elf,
};

#[doc(hidden)]
pub use rable_x86_model::{
    SelectedCompanionBody, SelectedCompanionCall, SelectedCompanionWrapper,
    check_selected_companion_body, check_selected_companion_wrapper,
};

#[doc(hidden)]
pub use rable_x86_model::implicit_byte_owner as implicit_machine;
#[doc(hidden)]
pub use rable_x86_model::implicit_file_owner as implicit_file_machine;
#[doc(hidden)]
pub use rable_x86_model::stream_owner_cutpoints as stream_machine;

#[doc(hidden)]
pub use rable_x86_model::{
    DynamicFixedSharedArrayPlan, FixedSharedArrayObservation, FixedSharedArrayOp,
    FixedSharedArrayPlan, FixedSharedRead, model_closed_o0_dynamic_fixed_shared_array,
    model_closed_o0_fixed_shared_array,
};

#[doc(hidden)]
pub use rable_x86_model::{
    SharedSliceLeaf, SharedSliceObservation, SharedSliceOp, SharedSlicePlan, SharedSliceRead,
    model_closed_o0_partial_shared_slice_elf, model_closed_o0_shared_slice_elf,
};

#[doc(hidden)]
pub use rable_x86_model::{
    FixedExclusiveArrayObservation, FixedExclusiveArrayOp, FixedExclusiveArrayPlan,
    FixedExclusiveEvent, model_closed_o0_fixed_exclusive_array,
};
#[doc(hidden)]
pub fn reference_fixed_exclusive_array_effect(
    program: &Program,
    entry: &str,
    cells: &[Value],
    fuel: u64,
) -> Result<(Value, Vec<Value>), String> {
    machine::fixed_exclusive_array_effect(program, entry, cells, fuel)
        .map_err(|why| format!("fixed exclusive original source effect: {why:?}"))
}
