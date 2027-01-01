//! A bounded interpreter for the subset of Linux x86-64 ELF used by Rable.
//! It decodes but never executes the input on the host. A successful result
//! is one concrete observation, not a proof of equivalence or termination.

use iced_x86::{Decoder, DecoderOptions, Instruction, Mnemonic as M, OpKind as K, Register as R};
use std::collections::BTreeMap;
mod bulk_stdio;
mod own_byte_stdio_callback;
pub use own_byte_stdio_callback::{
    OwnByteCallback, OwnByteStdioObservation, model_own_byte_stdio_callback,
};
mod o0_copy;
mod o0_fixed_exclusive_array;
#[doc(hidden)]
pub use o0_fixed_exclusive_array::{
    FixedExclusiveArrayObservation, FixedExclusiveArrayOp, FixedExclusiveArrayPlan,
    FixedExclusiveEvent, model_closed_o0_fixed_exclusive_array,
};
mod o0_shared_array;
mod o0_shared_slice;
#[doc(hidden)]
pub use o0_copy::{
    CopyDynamicArm, CopyDynamicStage, CopySumGuard, model_closed_o0_dynamic_copy_elf,
    model_closed_o0_sum_copy_elf,
};
#[doc(hidden)]
pub use o0_copy::{
    CopyMachineBlock, CopyMachineEvent, CopyMachineFill, CopyMachineFillKind,
    CopyMachineObservation, CopyMachinePlan, CopyMachineStage, CopyMachineTail,
    model_closed_o0_copy_elf,
};
#[doc(hidden)]
pub use o0_shared_array::{
    DynamicFixedSharedArrayPlan, FixedSharedArrayObservation, FixedSharedArrayOp,
    FixedSharedArrayPlan, FixedSharedRead, model_closed_o0_dynamic_fixed_shared_array,
    model_closed_o0_fixed_shared_array,
};
#[doc(hidden)]
pub use o0_shared_slice::{
    SharedSliceLeaf, SharedSliceObservation, SharedSliceOp, SharedSlicePlan, SharedSliceRead,
    model_closed_o0_partial_shared_slice_elf, model_closed_o0_shared_slice_elf,
};
mod o0_calls;
mod o0_ordinary_copy;
mod o0_selected_companion;
mod o0_selected_copy;
#[doc(hidden)]
pub use o0_calls::{
    O0CallEvent, O0CallSiteId, O0MachineCall, O0MachineFunction, O0MachineObservation,
    O0MachinePlan, O0WordKind, model_closed_o0_calls_elf,
};
#[doc(hidden)]
pub use o0_ordinary_copy::{
    OrdinaryCopyEvent, OrdinaryCopyFrame, OrdinaryCopyObservation, OrdinaryCopyPlan,
    OrdinaryCopyProbe, OrdinaryCopyResult, OrdinaryCopySite, OrdinaryStackCopyObservation,
    OrdinaryStackWord, model_ordinary_register_copy_elf, model_ordinary_stack32_copy_elf,
};
#[doc(hidden)]
pub use o0_selected_companion::{
    SelectedCompanionBody, SelectedCompanionCall, SelectedCompanionWrapper,
    check_selected_companion_body, check_selected_companion_wrapper, check_selected_copy_wrapper,
};
#[doc(hidden)]
pub use o0_selected_copy::{
    CopyCallModelFrame, CopyCallModelObservation, CopyCallModelPlan, CopyCallModelSite,
    CopyCheckpoint, model_selected_copy_calls_elf,
};
mod o0_loop;

#[doc(hidden)]
pub use o0_calls::{
    WideCallFunction, WideCallTail, model_closed_o0_stack32_calls_elf,
    model_closed_o0_wide_calls_elf, model_selected_o0_stack8_calls_elf,
    model_selected_o0_stack32_calls_elf, model_selected_o0_wide_calls_elf,
};
mod o0_width;
#[doc(hidden)]
pub use o0_loop::{
    O0LoopEdge, O0LoopEdgeKind, O0LoopEvent, O0LoopMachinePlan, O0LoopObservation,
    model_closed_o0_loop_elf,
};
#[doc(hidden)]
pub use o0_width::{
    WidthCompare, WidthGuardKind, WidthGuardPlan, WidthGuardRegion, check_closed_o0_width_guards,
    check_selected_o0_width_guards,
};
mod closed_heap_map;
pub use closed_heap_map::{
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
mod closed_text_append_observation;
mod path_image_cpu;
mod path_image_cpu_driver;
mod path_image_cpu_runtime;
#[doc(hidden)]
pub mod path_image_transport;
#[doc(hidden)]
pub use path_image_cpu::{PathImageMachineObservation, model_closed_path_image_elf};
#[doc(hidden)]
pub use path_image_cpu_driver::{PathImageAllocationObservation, PathImageBufferRole};
mod path_image_catalog;
pub use path_image_catalog::{
    PathImageBufferStateRange, PathImageMachineCall, PathImageMachineCatalog,
    PathImageMachineOrigin, PathImageMachinePlan, PathImageMachineRange, PathImageSyscallSite,
    PathImageTailTransfer, PathRuntimeEffectRole, authenticate_path_image_machine_catalog,
};
mod path_pair_start;
pub use path_pair_start::{
    PathPairClassification, PathPairStartObservation, model_closed_path_pair_start,
};
mod file_fold;
mod own_fold_copy;
#[doc(hidden)]
pub use own_fold_copy::{
    FoldCopyActivity, FoldCopyBlock, FoldCopyBranch, FoldCopyCall, FoldCopyEdge, FoldCopyEdgeKind,
    FoldCopyEvent, FoldCopyFrame, FoldCopyId, FoldCopyNamespace, FoldCopyOrigin, FoldCopyResult,
    FoldCopyRoot, FoldCopyStats, OwnFoldCopyPlan, StackedCopyCall, StackedCopyIngress,
    StackedCopyInstall, StackedCopyPlan, decode_fold_copy_branches,
};
mod file_fold_report_ledger;
mod file_fold_scratch;
pub use closed_text_append_observation::{
    TextAppendAccess, TextAppendAllocation, TextAppendCallSite, TextAppendObservation,
    TextAppendOwner, TextAppendRoute, check_text_append_observation,
};
mod file_io;
mod file_prefix_composite;
pub use file_fold::{
    FileFoldFrame, FileFoldObservation, FileFoldReportObservation, FileFoldStep,
    OwnFoldCopyObservation, OwnFoldCopyReportObservation, model_closed_file_fold_elf,
    model_closed_file_fold_report_elf, model_closed_own_fold_copy_elf,
    model_closed_own_fold_copy_report_elf, model_closed_own_stacked_fold_copy_elf,
    model_closed_own_stacked_fold_copy_report_elf,
};
pub use file_fold_report_ledger::FileFoldReportFrame;
pub use file_io::{
    DescriptorEvent, DescriptorRole, ElfFileObservation, ElfFileValidatorObservation,
    FileClosePolicy, FileOpenObservation, FileOpenOutcome, FileOpenPolicy, FilePolicy,
    FileReadObservation, FileReadPolicy, FileValidatorPolicy, FileValidatorRead,
    FileValidatorReadObservation, FileValidatorReadRole, FileValidatorResponseKind,
    MAX_VALIDATOR_BYTES, OpenFailure,
};
pub use file_prefix_composite::{
    ElfFilePrefixCompositeObservation, FilePrefixAllocationObservation, FilePrefixAllocationRole,
    FilePrefixCallObservation, FilePrefixCompositePolicy, model_closed_file_prefix_composite_elf,
};
mod byte_memory;
mod closed_resource_fixture;
pub use bulk_stdio::{
    BulkReadObservation, BulkResponseKind, BulkStdin, BulkStreamPolicy, ElfBulkStreamObservation,
    MAX_BULK_BYTES,
};
pub use closed_resource_fixture::{
    CanonicalMixedMissingResponse, CanonicalMixedResourceObservation, CanonicalMixedResourcePlan,
    CanonicalMixedResourceRun, CanonicalNestedMissingResponse, CanonicalNestedPureObservation,
    CanonicalNestedPureSite, CanonicalNestedReserveSite, CanonicalNestedResourceObservation,
    CanonicalNestedResourcePlan, CanonicalNestedResourceReturnObservation,
    CanonicalNestedResourceReturnSite, CanonicalNestedResourceRun, CanonicalNestedRole,
    MixedPureCallObservation, MixedPureCallSite, MixedPureFunction, MixedPureNestedObservation,
    MixedReserveSite, capture_canonical_mixed_result_store,
    model_closed_canonical_nested_resource_elf_checked,
    model_closed_canonical_resource_elf_checked,
};
pub use closed_resource_fixture::{
    ComposedMutationBoundary, ComposedMutationFixtureFrame, ComposedMutationFixturePlan,
    ComposedMutationObservation, ComposedTypedAbi, ComposedTypedBoundary, ComposedTypedCallSite,
    ComposedTypedCopyBinding, ComposedTypedEvent, ComposedTypedFixtureFrame,
    ComposedTypedFixturePlan, ComposedTypedMarkerSite, ComposedTypedObservation,
    ComposedTypedOwnerBinding, ComposedTypedPhase, ComposedTypedPrimitiveObservation,
    PairMachineAbi, PairMachineBinding, PairMachineBoundary, PairMachineCallSite, PairMachineEdge,
    PairMachineFrame, PairMachineHolder, PairMachineObservation, PairMachinePlan,
    PairMachineReturn, ResourceFixtureAllocation, ResourceFixtureArgument, ResourceFixtureEvent,
    ResourceFixtureFrame, ResourceFixtureFunction, ResourceFixtureObservation,
    ResourceFixturePrimitive, ResourceFixtureRole, ResourceFixtureSite, ResourceFixtureSnapshot,
    ResourceFixtureTarget, ResourceFixtureValue, ResourceGraphEvent, ResourceGraphFrame,
    ResourceGraphObservation, ResourceGraphResult, ResourceGraphReturnOrigin, ResourceGraphSite,
    ResourceGraphTarget, ResourceGraphValue, TextAppendLinkedSite,
    TextTypedAppendDecodedObservation, TextTypedAppendFixturePlan, TypedGraphFixtureFrame,
    TypedGraphFixtureObservation, TypedGraphShape, TypedMutationBoundary, TypedMutationCallGuard,
    TypedMutationCallSite, TypedMutationExitKind, TypedMutationExitOperation,
    TypedMutationExitSite, TypedMutationFixtureFrame, TypedMutationMarkerOutcome,
    TypedMutationMarkerSite, TypedMutationObservation, TypedMutationPrimitive,
    TypedMutationPrimitiveObservation, TypedMutationProfile, TypedMutationSite,
    TypedSampleBoundary, TypedSampleCallSite, TypedSampleCopy, TypedSampleCopyObservation,
    TypedSampleFixtureFrame, TypedSampleFixtureObservation, TypedSampleMarker, TypedSampleOwner,
    TypedSampleOwnerBinding, TypedSamplePrimitiveObservation, model_closed_composed_mutation_elf,
    model_closed_composed_typed_elf, model_closed_resource_fixture_elf,
    model_closed_resource_graph_elf, model_closed_scoped_pair_elf, model_closed_typed_graph_elf,
    model_closed_typed_mutation_elf, model_closed_typed_sample_fixture_elf,
};
pub use closed_resource_fixture::{
    ScopedMachineAccess, ScopedMachineBinding, ScopedMachineBoundary, ScopedMachineEdge,
    ScopedMachineHelper, ScopedMachineObservation, model_closed_scoped_typed_elf,
};
pub use closed_resource_fixture::{
    TextTypedAbi, TextTypedBoundary, TextTypedConversion, TextTypedConversionSite, TextTypedEvent,
    TextTypedFixtureFrame, TextTypedFixturePlan, TextTypedFlavor, TextTypedMarkerSite,
    TextTypedObservation, TextTypedOwner, TextTypedOwnerBinding, TextTypedPhase,
    TextTypedPrimitiveObservation, TextTypedUtf8CallSite, TextTypedUtf8Observation,
    model_closed_text_append_elf, model_closed_text_typed_elf,
};
mod byte_stdio;
mod closed_stream_fixture;
mod mini_compiler_fixture;
mod mini_target_fixture;
pub use mini_compiler_fixture::{
    MiniCompilerObservation, MiniCompilerPlan, model_closed_mini_compiler_elf,
};
pub use mini_target_fixture::model_closed_mini_target_elf;
mod repeated_stream_fixture;
pub use closed_stream_fixture::{
    ClosedStreamFixtureFrame, ClosedStreamFixtureObservation, StreamFixtureStepObservation,
    model_closed_stream_fixture_elf,
};
pub use repeated_stream_fixture::{
    OwnRepeatedStreamObservation, OwnStreamCutpoint, RepeatedStreamFixtureFrame,
    RepeatedStreamFixtureObservation, RepeatedStreamLineObservation, RepeatedStreamModelError,
    RepeatedStreamStop, StreamFixtureScalar, model_repeated_own_stream_copy_elf,
    model_repeated_own_stream_copy_elf_at_cutpoint, model_repeated_stream_fixture_elf,
    model_repeated_stream_fixture_elf_checked,
};
mod line_report_stdio;
mod line_stdio;
pub use byte_stdio::{
    ElfStdioObservation, ElfStreamObservation, MAX_STREAM_READS, ReportWriteObservation,
    ReportWriteReply, Stdin, StdioPolicy, Stdout, StreamPolicy, WriteObservation,
};
pub use line_report_stdio::{
    ElfPureLineReportObservation, LineReportMissing, ReportHelperCallObservation,
    ReportWriteCompletion, model_linux_pure_line_report_elf, model_missing_line_report_reply,
};
pub use line_stdio::{
    ElfPureLineStdioObservation, LineHelperCallObservation, model_linux_pure_line_stdio_elf,
};

/// Result of reaching the modeled Linux exit syscall.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ElfObservation {
    /// Status observable by a waiting Linux parent.
    pub exit: u8,
    /// Full RDI value passed to the exit syscall, before truncation.
    pub exit_arg: u64,
    /// Number of instructions modeled, including the exit syscall.
    pub instructions: u64,
}

fn err<T>(msg: &str) -> Result<T, String> {
    Err(msg.to_string())
}
fn word(bytes: &[u8], at: usize, len: usize) -> Result<u64, String> {
    let mut dst = [0; 8];
    let end = at.checked_add(len).ok_or("offset overflow")?;
    dst.get_mut(..len)
        .ok_or("invalid word width")?
        .copy_from_slice(bytes.get(at..end).ok_or("truncated ELF")?);
    Ok(u64::from_le_bytes(dst))
}
struct Load<'a> {
    addr: u64,
    data: &'a [u8],
}
struct Image<'a> {
    entry: u64,
    byte_profile: bool,
    code: Vec<Load<'a>>,
    readonly: Vec<Load<'a>>,
}

impl<'a> Image<'a> {
    fn new(b: &'a [u8], mut memory: Option<&mut byte_memory::Memory>) -> Result<Self, String> {
        if b.get(..7) != Some(b"\x7fELF\x02\x01\x01")
            || word(b, 16, 2)? != 2
            || word(b, 18, 2)? != 62
            || word(b, 20, 4)? != 1
        {
            return err("requires a static little-endian ELF64 x86-64 ET_EXEC");
        }
        let entry = word(b, 24, 8)?;
        let off = usize::try_from(word(b, 32, 8)?).map_err(|_| "invalid table offset")?;
        let n = word(b, 56, 2)? as usize;
        if word(b, 52, 2)? != 64 || word(b, 54, 2)? != 56 || n == 0 || n > 256 {
            return err("unsupported ELF header");
        }
        let table_end = off.checked_add(n * 56).ok_or("table overflow")?;
        let table = b.get(off..table_end).ok_or("truncated program headers")?;
        let mut code = Vec::new();
        let mut readonly = Vec::new();
        let mut ranges = Vec::new();
        for p in table.as_chunks::<56>().0 {
            let kind = word(p, 0, 4)?;
            let flags = word(p, 4, 4)?;
            if matches!(kind, 2 | 3 | 7) {
                return err("dynamic, interpreted or TLS image unsupported");
            }
            if kind != 1 {
                continue;
            }
            let offset = word(p, 8, 8)?;
            let addr = word(p, 16, 8)?;
            let filesz = word(p, 32, 8)?;
            let memsz = word(p, 40, 8)?;
            let end = addr.checked_add(memsz).ok_or("segment overflow")?;
            if memsz < filesz
                || ranges.iter().any(|&(lo, hi)| addr < hi && lo < end)
                || (addr < STACK_TOP && STACK_LOW < end)
            {
                return err("invalid or overlapping segment");
            }
            if memory.is_some() && addr < byte_memory::ARENA_END && byte_memory::ARENA_START < end {
                return err("segment overlaps byte-buffer mapping arena");
            }
            ranges.push((addr, end));
            let stop = offset.checked_add(filesz).ok_or("file segment overflow")?;
            let data = b
                .get(
                    usize::try_from(offset).map_err(|_| "offset out of range")?
                        ..usize::try_from(stop).map_err(|_| "offset out of range")?,
                )
                .ok_or("invalid file segment")?;
            if let Some(memory) = memory.as_deref_mut()
                && flags & 2 != 0
            {
                if flags != 6 {
                    return err("unsupported writable segment permissions");
                }
                memory.static_segment(addr, data, memsz)?;
            }
            if flags & 6 == 4 {
                readonly.push(Load { addr, data });
            }
            if flags & 1 != 0 {
                if flags & 2 != 0 {
                    return err("writable executable segment unsupported");
                }
                code.push(Load { addr, data });
            }
        }
        Ok(Self {
            entry,
            byte_profile: memory.is_some(),
            code,
            readonly,
        })
    }
    fn instr(&self, ip: u64) -> Result<Instruction, String> {
        for s in &self.code {
            if let Some(bytes) = ip
                .checked_sub(s.addr)
                .and_then(|n| usize::try_from(n).ok())
                .and_then(|n| s.data.get(n..))
                .filter(|b| !b.is_empty())
            {
                let decoder = &mut Decoder::with_ip(64, bytes, ip, DecoderOptions::NONE);
                let i = decoder.decode();
                if i.is_invalid()
                    || i.has_lock_prefix()
                    || i.has_rep_prefix()
                    || i.has_repne_prefix()
                    || (i.segment_prefix() != R::None
                        && !(self.byte_profile
                            && i.mnemonic() == M::Nop
                            && i.segment_prefix() == R::CS))
                {
                    return Err(format!(
                        "unsupported instruction or prefix {:?} at {ip:#x}",
                        i.mnemonic()
                    ));
                }
                return Ok(i);
            }
        }
        err("instruction pointer outside executable bytes")
    }
}

const STACK_TOP: u64 = 0x0000_7fff_0000_0000;
const STACK_LOW: u64 = STACK_TOP - (1 << 18);
const FULL: u64 = u64::MAX;
#[derive(Clone, Copy, Default)]
struct Reg {
    value: u64,
    known: u64,
}
#[derive(Clone, Copy, Default)]
struct Flags {
    zf: Option<bool>,
    sf: Option<bool>,
    of: Option<bool>,
    cf: Option<bool>,
}
fn mask(bytes: usize) -> Result<u64, String> {
    match bytes {
        1 => Ok(0xff),
        2 => Ok(0xffff),
        4 => Ok(0xffff_ffff),
        8 => Ok(FULL),
        _ => err("invalid scalar width"),
    }
}
fn gpr(r: R) -> Result<(usize, usize), String> {
    let full = r.full_register() as u32;
    if !(R::RAX as u32..=R::R15 as u32).contains(&full)
        || matches!(r, R::AH | R::BH | R::CH | R::DH)
    {
        return err("unsupported general register");
    }
    Ok(((full - R::RAX as u32) as usize, r.size()))
}
struct Cpu<'a> {
    image: Image<'a>,
    r: [Reg; 16],
    stack: BTreeMap<u64, u8>,
    file_fold_window: Option<file_fold_scratch::Window>,
    mini_stack: Option<mini_compiler_fixture::StackGuard>,
    // Only the fixed aggregate fixture observer arms this bounded write bitmap.
    fixture_result: Option<closed_stream_fixture::ResultSlot>,
    repeated_state_slot: Option<closed_stream_fixture::ResultSlot>,
    // Empty except during the fixed private resource fixture observation.
    resource_frames: Vec<closed_resource_fixture::RoleWrites>,
    memory: Option<byte_memory::Memory>,
    stdio: Option<byte_stdio::Environment>,
    stream: Option<byte_stdio::StreamEnvironment<'a>>,
    bulk: Option<bulk_stdio::Environment<'a>>,
    file: Option<file_io::Environment<'a>>,
    xmm: [Option<[u8; 16]>; 16],
    flags: Flags,
    ip: u64,
}
impl Cpu<'_> {
    fn reg(&self, r: R) -> Result<u64, String> {
        let (index, w) = gpr(r)?;
        let m = mask(w)?;
        let slot = self.r[index];
        if slot.known & m != m {
            return err("read of unspecified register");
        }
        Ok(slot.value & m)
    }
    fn setreg(&mut self, r: R, v: u64) -> Result<(), String> {
        let (index, w) = gpr(r)?;
        let m = mask(w)?;
        let slot = &mut self.r[index];
        if w == 4 {
            slot.value = v & m;
            slot.known = FULL;
        } else {
            slot.value = (slot.value & !m) | (v & m);
            slot.known |= m;
        }
        Ok(())
    }
    /// Bitwise operations can discard unspecified high bits (a common pattern
    /// after SETcc). Carry per-bit knowledge, never assuming them zero.
    fn known_operand(&self, i: &Instruction, k: u32) -> Result<Reg, String> {
        if i.op_kind(k) == K::Register {
            let (j, w) = gpr(i.op_register(k))?;
            let m = mask(w)?;
            let x = self.r[j];
            Ok(Reg {
                value: x.value & m,
                known: x.known & m,
            })
        } else {
            Ok(Reg {
                value: self.read(i, k)?,
                known: FULL,
            })
        }
    }
    fn bitop(&mut self, i: &Instruction) -> Result<(), String> {
        let w = Self::width(i, 0)?;
        let width = mask(w)?;
        let sign = 1u64 << (w * 8 - 1);
        let a = self.known_operand(i, 0)?;
        let b = self.known_operand(i, 1)?;
        let same = i.op0_kind() == K::Register
            && i.op1_kind() == K::Register
            && i.op0_register() == i.op1_register();
        let both = a.known & b.known;
        let (v, known) = match i.mnemonic() {
            M::Test | M::And => (
                a.value & b.value,
                both | (a.known & !a.value) | (b.known & !b.value),
            ),
            M::Or => (
                a.value | b.value,
                both | (a.known & a.value) | (b.known & b.value),
            ),
            M::Xor if same => (0, FULL),
            M::Xor => (a.value ^ b.value, both),
            _ => return err("invalid bit operation"),
        };
        let known = known & width;
        let v = v & known;
        self.flags = Flags {
            cf: Some(false),
            of: Some(false),
            sf: (known & sign != 0).then_some(v & sign != 0),
            zf: if v != 0 {
                Some(false)
            } else {
                (known == width).then_some(true)
            },
        };
        if i.mnemonic() == M::Test {
            return Ok(());
        }
        if known == width {
            return self.write(i, 0, v);
        }
        if i.op0_kind() != K::Register {
            return err("storing unspecified bits unsupported");
        }
        let (j, _) = gpr(i.op0_register())?;
        self.setreg(i.op0_register(), v)?;
        self.r[j].known = (self.r[j].known & !width) | known;
        Ok(())
    }
    fn addr(&self, i: &Instruction) -> Result<u64, String> {
        if i.is_ip_rel_memory_operand() {
            return Ok(i.ip_rel_memory_address());
        }
        let mut a = i.memory_displacement64();
        if i.memory_base() != R::None {
            if i.memory_base().size() != 8 {
                return err("non-64-bit addressing unsupported");
            }
            a = a.wrapping_add(self.reg(i.memory_base())?);
        }
        if i.memory_index() != R::None {
            if i.memory_index().size() != 8 {
                return err("non-64-bit addressing unsupported");
            }
            a = a.wrapping_add(
                self.reg(i.memory_index())?
                    .wrapping_mul(i.memory_index_scale().into()),
            );
        }
        Ok(a)
    }
    fn stack_range(a: u64, w: usize) -> Result<(), String> {
        mask(w)?;
        if a < STACK_LOW || a.checked_add(w as u64).is_none_or(|e| e > STACK_TOP) {
            return err("memory outside modeled stack");
        }
        Ok(())
    }
    fn mem(&self, a: u64, w: usize) -> Result<u64, String> {
        if let Some(memory) = &self.memory {
            memory.check_mixed_access(a, w, false)?;
        }
        mask(w)?;
        let mut bytes = [0; 8];
        if self
            .memory
            .as_ref()
            .is_some_and(|m| m.read(a, &mut bytes[..w]))
        {
            if let Some(watch) = &self.file_fold_window {
                watch.mapped(a, &bytes[..w], false)?;
            }
            return Ok(u64::from_le_bytes(bytes));
        }
        for seg in &self.image.readonly {
            if let Some(off) = a
                .checked_sub(seg.addr)
                .and_then(|off| usize::try_from(off).ok())
                && off < seg.data.len()
            {
                if let Some(guard) = &self.mini_stack
                    && self.image.code.iter().any(|code| {
                        a.checked_add(w as u64).is_some_and(|end| {
                            a < code.addr.saturating_add(code.data.len() as u64) && code.addr < end
                        })
                    })
                {
                    guard.literal_access(a, w)?;
                }
                return word(seg.data, off, w);
            }
        }
        // Immutable image reads are resolved above; mini guard applies only to actual stack reads.
        if let Some(guard) = &self.mini_stack {
            guard
                .access(a, w, false)
                .map_err(|why| format!("{why}: read {a:#x}/{w}"))?;
        }
        Self::stack_range(a, w)?;
        let mut b = [0; 8];
        for (off, byte) in b[..w].iter_mut().enumerate() {
            *byte = *self
                .stack
                .get(&(a + off as u64))
                .ok_or("uninitialized stack read")?;
        }
        let v = u64::from_le_bytes(b);
        if let Some(window) = &self.file_fold_window {
            window.note(a, w, file_fold_scratch::Direction::Read, v)?;
        }
        Ok(v)
    }
    fn setmem(&mut self, a: u64, w: usize, v: u64) -> Result<(), String> {
        if let Some(memory) = &self.memory {
            memory.check_mixed_access(a, w, true)?;
        }
        if let Some(guard) = &self.mini_stack {
            guard
                .access(a, w, true)
                .map_err(|why| format!("{why}: write {a:#x}/{w}"))?;
        }
        mask(w)?;
        if self
            .memory
            .as_mut()
            .is_some_and(|m| m.write(a, &v.to_le_bytes()[..w]))
        {
            if let Some(watch) = &self.file_fold_window {
                watch.mapped(a, &v.to_le_bytes()[..w], true)?;
            }
            return Ok(());
        }
        Self::stack_range(a, w)?;
        if let Some(window) = &self.file_fold_window {
            window.note(a, w, file_fold_scratch::Direction::Write, v)?;
        }
        if let Some(guard) = &mut self.mini_stack {
            guard.note_write(a, w);
        }
        for (j, b) in v.to_le_bytes()[..w].iter().enumerate() {
            self.stack.insert(a + j as u64, *b);
        }
        if let Some(slot) = &mut self.fixture_result {
            slot.note_write(a, w);
        }
        if let Some(slot) = &mut self.repeated_state_slot {
            slot.note_write(a, w);
        }
        for frame in &mut self.resource_frames {
            frame.note_write(a, w);
        }
        Ok(())
    }
    fn width(i: &Instruction, k: u32) -> Result<usize, String> {
        match i.op_kind(k) {
            K::Register => Ok(i.op_register(k).size()),
            K::Memory => Ok(i.memory_size().size()),
            _ => err("unsupported operand width"),
        }
    }
    fn read(&self, i: &Instruction, k: u32) -> Result<u64, String> {
        Ok(match i.op_kind(k) {
            K::Register => self.reg(i.op_register(k))?,
            K::Memory => self.mem(self.addr(i)?, Self::width(i, k)?)?,
            K::Immediate8 => i.immediate8().into(),
            K::Immediate16 => i.immediate16().into(),
            K::Immediate32 => i.immediate32().into(),
            K::Immediate64 => i.immediate64(),
            K::Immediate8to16 => i.immediate8to16() as u64,
            K::Immediate8to32 => i.immediate8to32() as u64,
            K::Immediate8to64 => i.immediate8to64() as u64,
            K::Immediate32to64 => i.immediate32to64() as u64,
            _ => return err("unsupported operand"),
        })
    }
    fn write(&mut self, i: &Instruction, k: u32, v: u64) -> Result<(), String> {
        match i.op_kind(k) {
            K::Register => self.setreg(i.op_register(k), v),
            K::Memory => self.setmem(self.addr(i)?, Self::width(i, k)?, v),
            _ => err("invalid destination"),
        }
    }
    fn push(&mut self, v: u64) -> Result<(), String> {
        let sp = self.reg(R::RSP)?.checked_sub(8).ok_or("stack overflow")?;
        self.setmem(sp, 8, v)?;
        self.setreg(R::RSP, sp)
    }
    fn pop(&mut self) -> Result<u64, String> {
        let sp = self.reg(R::RSP)?;
        let v = self.mem(sp, 8)?;
        self.setreg(R::RSP, sp + 8)?;
        Ok(v)
    }
    fn target(i: &Instruction) -> Result<u64, String> {
        if i.op0_kind() != K::NearBranch64 {
            return err("indirect branch unsupported");
        }
        Ok(i.near_branch64())
    }
    /// File helper scratch is restricted to this modeled stack, not an
    /// arbitrary mapped pointer. The SysV red zone is the only permitted
    /// below-RSP extent. Never turn an integer into a host pointer.
    fn file_stack_range(&self, addr: u64, len: usize) -> Result<(), String> {
        if let Some(window) = &self.file_fold_window {
            window.syscall_scratch(addr, len)?;
        }
        let low = self
            .reg(R::RSP)?
            .checked_sub(128)
            .ok_or("stack underflow")?
            .max(STACK_LOW);
        if len == 0
            || addr < low
            || addr
                .checked_add(len as u64)
                .is_none_or(|end| end > STACK_TOP)
        {
            return err("file metadata/string outside private modeled stack");
        }
        Ok(())
    }

    fn file_c_string(&self, addr: u64, max: usize, stack: bool) -> Result<Vec<u8>, String> {
        let mut bytes = Vec::new();
        bytes
            .try_reserve_exact(max)
            .map_err(|_| "file pathname budget exceeded (inconclusive)")?;
        for off in 0..=max {
            let at = addr
                .checked_add(off as u64)
                .ok_or("file pathname address overflow")?;
            let byte = if stack {
                self.file_stack_range(at, 1)?;
                *self
                    .stack
                    .get(&at)
                    .ok_or("unspecified file pathname byte")?
            } else {
                self.image
                    .readonly
                    .iter()
                    .find_map(|s| {
                        let i = usize::try_from(at.checked_sub(s.addr)?).ok()?;
                        s.data.get(i).copied()
                    })
                    .ok_or("file internal string outside file-backed read-only bytes")?
            };
            if byte == 0 {
                return Ok(bytes);
            }
            if off == max {
                return err("unterminated or oversize modeled pathname");
            }
            bytes.push(byte);
        }
        err("unterminated modeled pathname")
    }

    fn file_stack_forget(&mut self, addr: u64, len: usize) -> Result<(), String> {
        self.file_stack_range(addr, len)?;
        for off in 0..len {
            self.stack.remove(&(addr + off as u64));
        }
        Ok(())
    }

    fn file_stack_write(&mut self, addr: u64, data: &[u8]) -> Result<(), String> {
        self.file_stack_range(addr, data.len())?;
        for (off, &byte) in data.iter().enumerate() {
            self.stack.insert(addr + off as u64, byte);
        }
        Ok(())
    }

    fn file_syscall(&mut self, number: u64) -> Result<u64, String> {
        let fd = self.reg(R::RDI)?;
        match number {
            257 => {
                let (addr, flags, mode) = (self.reg(R::RSI)?, self.reg(R::RDX)?, self.reg(R::R10)?);
                let (max, stack) = self.file.as_ref().unwrap().pathname_limit(fd)?;
                let path = self.file_c_string(addr, max, stack)?;
                self.file.as_mut().unwrap().openat(fd, &path, flags, mode)
            }
            332 => {
                let (path, flags, mask, out) = (
                    self.reg(R::RSI)?,
                    self.reg(R::RDX)?,
                    self.reg(R::R10)?,
                    self.reg(R::R8)?,
                );
                let path = self.file_c_string(path, 0, false)?;
                // Validate the entire 256-byte UAPI output before any reply.
                self.file_stack_range(out, 256)?;
                let (ret, fields) = self.file.as_mut().unwrap().statx(fd, &path, flags, mask)?;
                self.file_stack_forget(out, 256)?;
                if let Some(fields) = fields {
                    self.file_stack_write(out, &fields.mask.to_le_bytes())?;
                    self.file_stack_write(out + 28, &fields.mode.to_le_bytes())?;
                    self.file_stack_write(out + 32, &fields.ino.to_le_bytes())?;
                    self.file_stack_write(out + 136, &fields.major.to_le_bytes())?;
                    self.file_stack_write(out + 140, &fields.minor.to_le_bytes())?;
                }
                Ok(ret)
            }
            138 => {
                let out = self.reg(R::RSI)?;
                self.file_stack_range(out, 120)?;
                let (ret, fs) = self.file.as_mut().unwrap().fstatfs(fd)?;
                self.file_stack_forget(out, 120)?;
                if let Some(fs) = fs {
                    self.file_stack_write(out, &fs.to_le_bytes())?;
                }
                Ok(ret)
            }
            3 => self.file.as_mut().unwrap().close(fd),
            0 => {
                let (addr, requested) = (self.reg(R::RSI)?, self.reg(R::RDX)?);
                if self.file.as_ref().unwrap().is_validator() {
                    return self.file.as_mut().unwrap().read_validator(
                        self.memory.as_mut().unwrap(),
                        fd,
                        addr,
                        requested,
                    );
                }
                if requested != 1 {
                    return err("unsupported positive file read size");
                }
                let (offset, prefix) = self.memory.as_ref().unwrap().file_read_prefix(addr)?;
                let (ret, stored) = self
                    .file
                    .as_mut()
                    .unwrap()
                    .read(fd, requested, offset, prefix)?;
                if let Some(byte) = stored {
                    self.memory
                        .as_mut()
                        .unwrap()
                        .write_bulk_prefix(addr, requested, &[byte])?;
                }
                Ok(ret)
            }
            _ => err("unsupported file syscall"),
        }
    }

    fn conditional(&self, m: M) -> Result<bool, String> {
        let f = self.flags;
        let get = |v: Option<bool>| v.ok_or_else(|| "unspecified condition flags".to_string());
        Ok(match m {
            M::Je | M::Sete | M::Cmove => get(f.zf)?,
            M::Jne | M::Setne | M::Cmovne => !get(f.zf)?,
            M::Jl | M::Setl | M::Cmovl => get(f.sf)? != get(f.of)?,
            M::Jge | M::Setge | M::Cmovge => get(f.sf)? == get(f.of)?,
            M::Jle | M::Setle | M::Cmovle => get(f.zf)? || get(f.sf)? != get(f.of)?,
            M::Jg | M::Setg | M::Cmovg => !get(f.zf)? && get(f.sf)? == get(f.of)?,
            M::Jb | M::Setb | M::Cmovb => get(f.cf)?,
            M::Jae | M::Setae | M::Cmovae => !get(f.cf)?,
            M::Jbe | M::Setbe | M::Cmovbe => get(f.cf)? || get(f.zf)?,
            M::Ja | M::Seta | M::Cmova => !get(f.cf)? && !get(f.zf)?,
            M::Jo | M::Seto | M::Cmovo => get(f.of)?,
            M::Jno | M::Setno | M::Cmovno => !get(f.of)?,
            M::Sets if self.memory.is_some() => get(f.sf)?,
            // The closed map runtime tests the sign of a modeled mmap reply.
            // JS uses SF only, not the signed comparison SF xor OF.
            M::Js
                if self.file.is_some()
                    || self
                        .memory
                        .as_ref()
                        .is_some_and(|m| m.is_heap_map_fixture() || m.is_path_image_fixture()) =>
            {
                get(f.sf)?
            }
            M::Jns | M::Cmovns if self.memory.is_some() => !get(f.sf)?,
            _ => return err("unsupported condition"),
        })
    }
    fn step(&mut self, i: &Instruction) -> Result<Option<u64>, String> {
        self.ip = i.next_ip();
        let m = i.mnemonic();
        match m {
            M::Nop => {}
            // No indirect branches or CET state in this profile.
            M::Endbr64 if self.memory.is_some() => {}
            M::Mov
                if self.memory.is_some()
                    && i.op0_kind() == K::Register
                    && i.op1_kind() == K::Register =>
            {
                // Copy bit knowledge, not an invented concrete value. This
                // occurs when Cranelift copies a register after SETcc and
                // subsequently observes only its known low byte.
                let (src, sw) = gpr(i.op1_register())?;
                let (dst, dw) = gpr(i.op0_register())?;
                if sw != dw {
                    return err("mismatched register move width");
                }
                let m = mask(dw)?;
                let v = self.r[src];
                self.setreg(i.op0_register(), v.value & v.known & m)?;
                self.r[dst].known = (self.r[dst].known & !m) | (v.known & m);
            }
            M::Mov | M::Movzx | M::Movsx | M::Movsxd => {
                let mut v = self.read(i, 1)?;
                if matches!(m, M::Movsx | M::Movsxd) {
                    let n = 64 - 8 * Self::width(i, 1)?;
                    v = (((v << n) as i64) >> n) as u64;
                }
                self.write(i, 0, v)?;
            }
            M::Lea => {
                let v = self.addr(i)?;
                self.write(i, 0, v)?;
            }
            M::Push if i.op0_kind() == K::Register && i.op0_register().size() == 8 => {
                self.push(self.read(i, 0)?)?;
            }
            M::Push
                if self
                    .memory
                    .as_ref()
                    .is_some_and(|m| m.is_path_image_fixture())
                    && i.code() == iced_x86::Code::Push_rm64
                    && i.op0_kind() == K::Memory =>
            {
                // PUSH r/m64 reads the source using the pre-decrement RSP.
                let value = self.read(i, 0)?;
                self.push(value)?;
            }
            M::Pop if i.op0_kind() == K::Register && i.op0_register().size() == 8 => {
                let v = self.pop()?;
                self.write(i, 0, v)?;
            }
            M::Call => {
                let dest = if self.memory.is_some()
                    && i.op0_kind() == K::Register
                    && i.op0_register().size() == 8
                {
                    // Generated static runtime imports use a known absolute
                    // executable address in a register. Decode the mapped
                    // target before changing the stack; no host call occurs.
                    let target = self.reg(i.op0_register())?;
                    self.image.instr(target)?;
                    Self::stack_range(
                        self.reg(R::RSP)?.checked_sub(8).ok_or("stack overflow")?,
                        8,
                    )?;
                    target
                } else {
                    Self::target(i)?
                };
                self.push(self.ip)?;
                self.ip = dest;
            }
            M::Ret if i.op_count() == 0 && i.code() == iced_x86::Code::Retnq => {
                self.ip = self.pop()?;
            }
            M::Jmp => self.ip = Self::target(i)?,
            M::Je
            | M::Jne
            | M::Jl
            | M::Jge
            | M::Jle
            | M::Jg
            | M::Jb
            | M::Jae
            | M::Jbe
            | M::Ja
            | M::Jo
            | M::Jno
            | M::Jns
            | M::Js => {
                if self.conditional(m)? {
                    self.ip = Self::target(i)?;
                }
            }
            M::Sete
            | M::Setne
            | M::Setl
            | M::Setge
            | M::Setle
            | M::Setg
            | M::Setb
            | M::Setae
            | M::Setbe
            | M::Seta
            | M::Seto
            | M::Setno
            | M::Sets => {
                let v = u64::from(self.conditional(m)?);
                self.write(i, 0, v)?;
            }
            // The bulk-read adapter selects the normalized result using SF.
            // Admit only the observed 64-bit register form, not memory CMOV.
            M::Cmovns
                if self.memory.is_some()
                    && i.op0_kind() == K::Register
                    && i.op1_kind() == K::Register
                    && Self::width(i, 0)? == 8
                    && Self::width(i, 1)? == 8 =>
            {
                let src = self.read(i, 1)?;
                if self.conditional(m)? {
                    self.write(i, 0, src)?;
                }
                // A false condition leaves the entire destination unchanged.
                // Neither outcome changes flags.
            }
            M::Cmove
            | M::Cmovne
            | M::Cmovl
            | M::Cmovge
            | M::Cmovle
            | M::Cmovg
            | M::Cmovb
            | M::Cmovae
            | M::Cmovbe
            | M::Cmova
            | M::Cmovo
            | M::Cmovno => {
                let src = self.read(i, 1)?;
                if self.conditional(m)? {
                    self.write(i, 0, src)?;
                } else if Self::width(i, 0)? == 4 {
                    let old = self.read(i, 0)?;
                    self.write(i, 0, old)?;
                }
            }
            M::Test | M::Xor | M::And | M::Or => self.bitop(i)?,
            M::Shl | M::Shr | M::Sar if matches!(Self::width(i, 0)?, 4 | 8) => {
                let w = Self::width(i, 0)?;
                let width = w * 8;
                let mask = mask(w)?;
                let sign = 1u64 << (width - 1);
                let a = self.read(i, 0)? & mask;
                let count = self.read(i, 1)? & (width as u64 - 1);
                // The hardware masks scalar counts. Rable's guard is separate
                // and must reject a source count outside the source word width.
                // Zero count preserves all flags.
                if count == 0 {
                    self.write(i, 0, a)?;
                } else {
                    let (v, cf) = match m {
                        M::Shl => ((a << count) & mask, (a >> (width as u64 - count)) & 1 != 0),
                        M::Shr => (a >> count, (a >> (count - 1)) & 1 != 0),
                        M::Sar => {
                            let shift = 64 - width;
                            let signed = ((a << shift) as i64) >> shift;
                            (
                                ((signed >> count) as u64) & mask,
                                (a >> (count - 1)) & 1 != 0,
                            )
                        }
                        _ => return err("invalid shift instruction"),
                    };
                    let of = (count == 1).then_some(match m {
                        M::Shl => (v & sign != 0) != cf,
                        M::Shr => a & sign != 0,
                        M::Sar => false,
                        _ => return err("invalid shift instruction"),
                    });
                    self.flags = Flags {
                        cf: Some(cf),
                        of,
                        zf: Some(v == 0),
                        sf: Some(v & sign != 0),
                    };
                    self.write(i, 0, v)?;
                }
            }
            M::Add | M::Sub | M::Cmp => {
                let w = Self::width(i, 0)?;
                let mask = mask(w)?;
                let sign = 1u64 << (w * 8 - 1);
                let (a, b) = (self.read(i, 0)? & mask, self.read(i, 1)? & mask);
                let (v, cf, of) = match m {
                    M::Add => {
                        let v = a.wrapping_add(b) & mask;
                        (
                            v,
                            u128::from(a) + u128::from(b) > u128::from(mask),
                            (!(a ^ b) & (a ^ v) & sign) != 0,
                        )
                    }
                    M::Sub | M::Cmp => {
                        let v = a.wrapping_sub(b) & mask;
                        (v, a < b, ((a ^ b) & (a ^ v) & sign) != 0)
                    }
                    _ => return err("invalid ALU operation"),
                };
                self.flags = Flags {
                    zf: Some(v == 0),
                    sf: Some(v & sign != 0),
                    cf: Some(cf),
                    of: Some(of),
                };
                if m != M::Cmp {
                    self.write(i, 0, v)?;
                }
            }
            M::Adc
                if self
                    .memory
                    .as_ref()
                    .is_some_and(|m| m.is_heap_map_fixture() || m.is_path_image_fixture()) =>
            {
                let w = Self::width(i, 0)?;
                let width = mask(w)?;
                let carry = u64::from(self.flags.cf.ok_or("unknown carry for adc")?);
                let (a, b) = (self.read(i, 0)? & width, self.read(i, 1)? & width);
                // Compute the exact unsigned sum with room for its carry.
                // Signed overflow is independently determined from the signed
                // operand sum, not from the truncated second operand + CF.
                let exact_unsigned = u128::from(a) + u128::from(b) + u128::from(carry);
                let v = exact_unsigned as u64 & width;
                let shift = 64 - w * 8;
                let signed = |x: u64| i128::from(((x << shift) as i64) >> shift);
                let exact_signed = signed(a) + signed(b) + i128::from(carry);
                let sign = 1i128 << (w * 8 - 1);
                self.flags = Flags {
                    cf: Some(exact_unsigned > u128::from(width)),
                    of: Some(exact_signed < -sign || exact_signed >= sign),
                    sf: Some(i128::from(v) & sign != 0),
                    zf: Some(v == 0),
                };
                self.write(i, 0, v)?;
            }
            M::Sbb if self.memory.is_some() => {
                let w = Self::width(i, 0)?;
                let m = mask(w)?;
                let carry = self.flags.cf.ok_or("unknown carry for sbb")? as u64;
                let same = i.op0_kind() == K::Register
                    && i.op1_kind() == K::Register
                    && i.op0_register() == i.op1_register();
                let (a, b) = if same {
                    (0, 0)
                } else {
                    (self.read(i, 0)? & m, self.read(i, 1)? & m)
                };
                let v = a.wrapping_sub(b).wrapping_sub(carry) & m;
                let shift = 64 - w * 8;
                let signed = |x: u64| (((x << shift) as i64) >> shift) as i128;
                let exact = signed(a) - signed(b) - carry as i128;
                let sign = 1i128 << (w * 8 - 1);
                self.flags = Flags {
                    cf: Some((a as u128) < b as u128 + carry as u128),
                    of: Some(exact < -sign || exact >= sign),
                    sf: Some(v as i128 & sign != 0),
                    zf: Some(v == 0),
                };
                self.write(i, 0, v)?;
            }
            M::Bt
                if self.memory.is_some()
                    && i.op0_kind() == K::Register
                    && matches!(Self::width(i, 0)?, 4 | 8)
                    && matches!(i.op1_kind(), K::Register | K::Immediate8) =>
            {
                // Register-only bit test: index modulo operand width. The
                // model claims only CF; all other arithmetic flags remain
                // unspecified, conservatively avoiding unsupported flag use.
                let bits = Self::width(i, 0)? * 8;
                let value = self.read(i, 0)?;
                let index = self.read(i, 1)? % (bits as u64);
                self.flags = Flags {
                    cf: Some(value & (1u64 << index) != 0),
                    ..Default::default()
                };
            }
            M::Inc | M::Dec if self.memory.is_some() => {
                let w = Self::width(i, 0)?;
                let mask = mask(w)?;
                let sign = 1u64 << (w * 8 - 1);
                let a = self.read(i, 0)? & mask;
                let v = if m == M::Inc {
                    a.wrapping_add(1)
                } else {
                    a.wrapping_sub(1)
                } & mask;
                self.flags.zf = Some(v == 0);
                self.flags.sf = Some(v & sign != 0);
                self.flags.of = Some(if m == M::Inc {
                    a == sign - 1
                } else {
                    a == sign
                });
                // INC and DEC do not modify CF.
                self.write(i, 0, v)?;
            }
            M::Xorps
                if self.memory.is_some()
                    && i.op0_kind() == K::Register
                    && i.op1_kind() == K::Register
                    && i.op0_register() == i.op1_register() =>
            {
                let dst = xmm_index(i.op0_register())?;
                self.xmm[dst] = Some([0; 16]);
            }
            M::Movaps
                if (self.file.is_some()
                    || self
                        .memory
                        .as_ref()
                        .is_some_and(byte_memory::Memory::is_path_image_fixture))
                    && i.op0_kind() == K::Memory
                    && i.op1_kind() == K::Register
                    && i.memory_size().size() == 16 =>
            {
                let value = self.xmm[xmm_index(i.op1_register())?]
                    .ok_or("read of unspecified vector register")?;
                let addr = self.addr(i)?;
                if addr % 16 != 0 {
                    return err("unaligned MOVAPS store");
                }
                // File helper initializes a private, aligned stack array.
                // No other vector operations or memory classes are admitted.
                self.file_stack_write(addr, &value)?;
            }
            M::Mul
                if (self.file.is_some()
                    || self
                        .memory
                        .as_ref()
                        .is_some_and(byte_memory::Memory::is_path_image_fixture))
                    && i.op0_kind() == K::Register
                    && Self::width(i, 0)? == 8 =>
            {
                // Unsigned MUL r64: exact full double-width product.
                // Only CF and OF are defined by the instruction.
                let lhs = self.reg(R::RAX)? as u128;
                let rhs = self.read(i, 0)? as u128;
                let result = lhs * rhs;
                let high = (result >> 64) as u64;
                self.setreg(R::RAX, result as u64)?;
                self.setreg(R::RDX, high)?;
                self.flags = Flags {
                    cf: Some(high != 0),
                    of: Some(high != 0),
                    ..Default::default()
                };
            }
            M::Movups
                if self.memory.is_some()
                    && i.op0_kind() == K::Memory
                    && i.op1_kind() == K::Register
                    && i.memory_size().size() == 16 =>
            {
                let val = self.xmm[xmm_index(i.op1_register())?]
                    .ok_or("read of unspecified vector register")?;
                let addr = self.addr(i)?;
                if let Some(window) = &self.file_fold_window {
                    window.mapped(addr, &val, true)?;
                }
                if !self.memory.as_mut().unwrap().write(addr, &val) {
                    if !self
                        .memory
                        .as_ref()
                        .is_some_and(|m| m.is_path_image_fixture())
                    {
                        return err("vector store outside modeled writable memory");
                    }
                    // The fixed driver zeroes adjacent outgoing ABI words with
                    // unaligned 128-bit stores. Check the entire stack window
                    // before making the two observable little-endian writes.
                    Self::stack_range(addr, 8)?;
                    Self::stack_range(
                        addr.checked_add(8).ok_or("vector stack extent overflow")?,
                        8,
                    )?;
                    for (n, lane) in val.as_chunks::<8>().0.iter().enumerate() {
                        self.setmem(addr + n as u64 * 8, 8, u64::from_le_bytes(*lane))?;
                    }
                }
            }
            M::Neg | M::Not => {
                let w = Self::width(i, 0)?;
                let width = mask(w)?;
                let sign = 1u64 << (w * 8 - 1);
                let a = self.read(i, 0)? & width;
                let v = if m == M::Neg {
                    let v = a.wrapping_neg() & width;
                    self.flags = Flags {
                        zf: Some(v == 0),
                        sf: Some(v & sign != 0),
                        cf: Some(a != 0),
                        of: Some(a == sign),
                    };
                    v
                } else {
                    (!a) & width
                };
                self.write(i, 0, v)?;
            }
            M::Cqo => {
                self.setreg(R::RDX, ((self.reg(R::RAX)? as i64) >> 63) as u64)?;
            }
            M::Idiv | M::Div if Self::width(i, 0)? == 8 => {
                let hi = self.reg(R::RDX)?;
                let lo = self.reg(R::RAX)?;
                let dividend = (u128::from(hi) << 64) | u128::from(lo);
                let b = self.read(i, 0)?;
                if b == 0 {
                    return err("zero divisor");
                }
                let (q, r) = if m == M::Idiv {
                    let a = dividend as i128;
                    let b = i128::from(b as i64);
                    let q = a
                        .checked_div(b)
                        .and_then(|x| i64::try_from(x).ok())
                        .ok_or("signed division overflow")?;
                    (q as u64, (a % b) as u64)
                } else {
                    let b = u128::from(b);
                    (
                        u64::try_from(dividend / b).map_err(|_| "unsigned division overflow")?,
                        (dividend % b) as u64,
                    )
                };
                self.setreg(R::RAX, q)?;
                self.setreg(R::RDX, r)?;
                self.flags = Flags::default();
            }
            M::Imul if (2..=3).contains(&i.op_count()) => {
                let w = Self::width(i, 0)?;
                let shift = 64 - 8 * w;
                let signed = |v: u64| i128::from(((v << shift) as i64) >> shift);
                let value = signed(self.read(i, i.op_count() - 2)?)
                    * signed(self.read(i, i.op_count() - 1)?);
                let v = value as u64 & mask(w)?;
                let overflow = signed(v) != value;
                self.write(i, 0, v)?;
                self.flags = Flags {
                    cf: Some(overflow),
                    of: Some(overflow),
                    ..Default::default()
                };
            }
            M::Syscall => {
                let number = self.reg(R::RAX)?;
                if number == 60 {
                    return Ok(Some(self.reg(R::RDI)?));
                }
                if self.memory.is_none() {
                    return err("unsupported Linux syscall");
                }
                let value = match number {
                    0 | 3 | 138 | 257 | 332 if self.file.is_some() => self.file_syscall(number)?,
                    0 if self.bulk.is_some() => {
                        let (fd, addr, requested) =
                            (self.reg(R::RDI)?, self.reg(R::RSI)?, self.reg(R::RDX)?);
                        self.bulk.as_mut().unwrap().read(
                            self.memory.as_mut().unwrap(),
                            fd,
                            addr,
                            requested,
                        )?
                    }
                    1 if self.bulk.is_some() => {
                        return err("stdout unsupported in bulk stream profile");
                    }
                    0 | 1 if self.stdio.is_some() || self.stream.is_some() => {
                        if number == 1
                            && self.stream.as_ref().is_some_and(|env| env.report.is_none())
                        {
                            return err("stdout unsupported in stream loop profile");
                        }
                        let (fd, addr, len) =
                            (self.reg(R::RDI)?, self.reg(R::RSI)?, self.reg(R::RDX)?);
                        // The pinned private runtime's asm uses one initialized
                        // scratch byte in the red zone at RSP-1. Do not model
                        // other addresses, descriptors or lengths as syscalls.
                        if fd != number
                            || len != 1
                            || self.reg(R::RSP)?.checked_sub(1) != Some(addr)
                        {
                            return err("unsupported one-byte stdio request");
                        }
                        Self::stack_range(addr, 1)?;
                        let byte = *self
                            .stack
                            .get(&addr)
                            .ok_or("stdio scratch byte is unspecified")?;
                        if number == 0 {
                            let (value, stored) = if let Some(stream) = self.stream.as_mut() {
                                stream.read()?
                            } else {
                                self.stdio.as_mut().unwrap().read()?
                            };
                            if let Some(byte) = stored {
                                self.stack.insert(addr, byte);
                            }
                            value
                        } else if let Some(stream) = self.stream.as_mut() {
                            stream
                                .report
                                .as_mut()
                                .ok_or("missing report write schedule")?
                                .write(byte)?
                        } else {
                            self.stdio.as_mut().unwrap().write(byte)?
                        }
                    }
                    9 if !self.stream.as_ref().is_some_and(|env| !env.allow_mapping)
                        && !self
                            .stdio
                            .as_ref()
                            .is_some_and(|env| env.policy.allow_mmap_at_most.is_none()) =>
                    {
                        let args = [
                            self.reg(R::RDI)?,
                            self.reg(R::RSI)?,
                            self.reg(R::RDX)?,
                            self.reg(R::R10)?,
                            self.reg(R::R8)?,
                            self.reg(R::R9)?,
                        ];
                        self.memory.as_mut().unwrap().map(args)?
                    }
                    11 if !self.stream.as_ref().is_some_and(|env| !env.allow_mapping)
                        && !self
                            .stdio
                            .as_ref()
                            .is_some_and(|env| env.policy.allow_mmap_at_most.is_none()) =>
                    {
                        let (addr, len) = (self.reg(R::RDI)?, self.reg(R::RSI)?);
                        self.memory.as_mut().unwrap().unmap(addr, len)?
                    }
                    _ => return err("unsupported Linux syscall"),
                };
                self.setreg(R::RAX, value)?;
                self.setreg(R::RCX, self.ip)?;
                // Do not assume values of R11 or arithmetic flags on return.
                self.r[gpr(R::R11)?.0] = Reg::default();
                self.flags = Flags::default();
            }
            _ => {
                return Err(format!(
                    "unsupported x86 instruction {m:?} at {:#x}",
                    i.ip()
                ));
            }
        }
        Ok(None)
    }
}

/// Decode and execute actual file-backed ELF instructions, without invoking
/// the host kernel. This is a bounded concrete experiment for one initial state.
pub fn model_linux_elf(bytes: &[u8], fuel: u64) -> Result<ElfObservation, String> {
    model(bytes, fuel, None, None, None, None, None).map(|(elf, _, _, _, _)| elf)
}

/// Opt-in interpreter for ordinary single-threaded byte-buffer runtime
/// fixtures. Allocation responses deterministically deny any request larger
/// than `allow_mmap_at_most` (0..=1 MiB); bounds outside this declared profile
/// are inconclusive. The default scalar model does not gain these capabilities.
pub fn model_linux_byte_buffer_elf(
    bytes: &[u8],
    fuel: u64,
    allow_mmap_at_most: u64,
) -> Result<ElfObservation, String> {
    if bytes.len() > 16 * 1024 * 1024 || fuel > 5_000_000 {
        return err("byte-buffer model budget exceeded (inconclusive)");
    }
    model(
        bytes,
        fuel,
        Some(byte_memory::Memory::new(allow_mmap_at_most)?),
        None,
        None,
        None,
        None,
    )
    .map(|(elf, _, _, _, _)| elf)
}

/// Opt-in one-byte stdio model, with the same finite ELF/fuel bounds as the
/// byte-buffer profile. A read or write is deterministic under this policy;
/// executing the model never consults actual standard input or output.
pub fn model_linux_stdio_elf(
    bytes: &[u8],
    fuel: u64,
    policy: StdioPolicy,
) -> Result<ElfStdioObservation, String> {
    if bytes.len() > 16 * 1024 * 1024 || fuel > 5_000_000 {
        return err("stdio model budget exceeded (inconclusive)");
    }
    let (elf, environment, _, _, _) = model(
        bytes,
        fuel,
        Some(byte_memory::Memory::new(
            policy.allow_mmap_at_most.unwrap_or(0),
        )?),
        Some(byte_stdio::Environment::new(policy)),
        None,
        None,
        None,
    )?;
    let environment = environment.ok_or("missing stdio observation")?;
    Ok(ElfStdioObservation {
        elf,
        stdin: environment.read,
        stdout: environment.write,
    })
}

/// Observation of the existing stdio model plus the actual invocation of one
/// compiler-linked scalar helper. This adds no decoded instruction, syscall,
/// memory capability or host execution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ElfPureByteStdioObservation {
    pub stdio: ElfStdioObservation,
    pub helper_calls: u8,
    pub helper_entry: u64,
}

struct ByteCallWatch {
    entry: u64,
    calls: u8,
}

impl ByteCallWatch {
    fn entered(&mut self, cpu: &Cpu<'_>, instruction: &Instruction) -> Result<(), String> {
        if cpu.ip != self.entry {
            return Ok(());
        }
        let env = cpu
            .stdio
            .as_ref()
            .ok_or("missing byte-call stdio environment")?;
        let Some(Stdin::Byte(byte)) = env.read else {
            return err("pure byte helper entered without a completed data read");
        };
        if instruction.mnemonic() != M::Call || self.calls != 0 || env.write.is_some() {
            return err("pure byte helper must be called exactly once before the write");
        }
        if cpu.reg(R::RDI)? != u64::from(byte) {
            return err("pure byte helper argument differs from the observed read byte");
        }
        self.calls = 1;
        Ok(())
    }
}

// Resolve exactly the compiler-private helper symbol from the candidate's
// own bounded ELF64 symbol/section metadata. No supplied address or symbol
// name can stand in for the actual linked definition.
fn pure_byte_helper_entry(bytes: &[u8]) -> Result<u64, String> {
    const NAME: &[u8] = b"rable_entry_scalar\0";
    if bytes.get(..7) != Some(b"\x7fELF\x02\x01\x01") {
        return err("pure byte helper symbol requires little-endian ELF64");
    }
    let off = usize::try_from(word(bytes, 40, 8)?).map_err(|_| "invalid section offset")?;
    let count = word(bytes, 60, 2)? as usize;
    if word(bytes, 58, 2)? != 64 || count == 0 || count > 1024 {
        return err("unsupported pure byte helper section table");
    }
    let table = bytes
        .get(
            off..off
                .checked_add(count * 64)
                .ok_or("section table overflow")?,
        )
        .ok_or("truncated section table")?;
    let section = |index: usize| -> Result<&[u8], String> {
        if index >= count {
            return err("invalid helper section index");
        }
        Ok(&table[index * 64..(index + 1) * 64])
    };
    let section_data = |header: &[u8]| -> Result<&[u8], String> {
        let start =
            usize::try_from(word(header, 24, 8)?).map_err(|_| "invalid section data offset")?;
        let size =
            usize::try_from(word(header, 32, 8)?).map_err(|_| "invalid section data size")?;
        bytes
            .get(start..start.checked_add(size).ok_or("section data overflow")?)
            .ok_or_else(|| "truncated section data".to_string())
    };
    let mut symbol_table = None;
    for header in table.as_chunks::<64>().0 {
        if word(header, 4, 4)? == 2 && symbol_table.replace(header).is_some() {
            return err("ambiguous pure byte helper symbol tables");
        }
    }
    let symbols = symbol_table.ok_or("missing pure byte helper symbol table")?;
    if word(symbols, 56, 8)? != 24 {
        return err("unsupported pure byte ELF symbol entry size");
    }
    let strings = section(word(symbols, 40, 4)? as usize)?;
    if word(strings, 4, 4)? != 3 {
        return err("invalid pure byte helper string table");
    }
    let strings = section_data(strings)?;
    let table = section_data(symbols)?;
    if table.len() % 24 != 0 || table.len() / 24 > 65_536 {
        return err("pure byte helper symbol table outside observation budget");
    }
    let mut result = None;
    for symbol in table.as_chunks::<24>().0 {
        let name = word(symbol, 0, 4)? as usize;
        if name >= strings.len() {
            return err("invalid pure byte ELF symbol name");
        }
        if strings.get(name..name.checked_add(NAME.len()).ok_or("symbol name overflow")?)
            != Some(NAME)
        {
            continue;
        }
        let info = symbol[4];
        let section = section(word(symbol, 6, 2)? as usize)?;
        let address = word(symbol, 8, 8)?;
        let size = word(symbol, 16, 8)?;
        let section_address = word(section, 16, 8)?;
        let section_end = section_address
            .checked_add(word(section, 32, 8)?)
            .ok_or("text section overflow")?;
        if info != 0x12
            || symbol[5] != 0
            || word(section, 4, 4)? != 1
            || word(section, 8, 8)? & 4 == 0
            || address == 0
            || size == 0
            || address < section_address
            || address
                .checked_add(size)
                .is_none_or(|end| end > section_end)
            || result.replace(address).is_some()
        {
            return err("invalid or ambiguous linked pure byte helper definition");
        }
    }
    result.ok_or_else(|| "missing linked pure byte helper definition".to_string())
}

/// Observe the actual decoded call entry after data input, before stdout.
/// Independently resolve the fixed helper symbol from the candidate ELF.
/// Only the existing single-byte stdio policy with no mapping is used.
pub fn model_linux_pure_byte_stdio_elf(
    bytes: &[u8],
    fuel: u64,
    stdin: Stdin,
    stdout: Stdout,
) -> Result<ElfPureByteStdioObservation, String> {
    if bytes.len() > 16 * 1024 * 1024 || fuel > 5_000_000 {
        return err("pure byte stdio model budget exceeded (inconclusive)");
    }
    let helper_entry = pure_byte_helper_entry(bytes)?;
    let mut watch = ByteCallWatch {
        entry: helper_entry,
        calls: 0,
    };
    let (elf, environment, _, _, _) = model_observed(
        bytes,
        fuel,
        Some(byte_memory::Memory::new(0)?),
        Some(byte_stdio::Environment::new(StdioPolicy {
            stdin,
            stdout,
            allow_mmap_at_most: None,
        })),
        None,
        None,
        None,
        Some(CallWatch::Byte(&mut watch)),
    )?;
    let environment = environment.ok_or("missing pure byte stdio observation")?;
    if watch.calls != u8::from(matches!(stdin, Stdin::Byte(_))) {
        return err("decoded helper call count does not match the supplied response");
    }
    Ok(ElfPureByteStdioObservation {
        stdio: ElfStdioObservation {
            elf,
            stdin: environment.read,
            stdout: environment.write,
        },
        helper_calls: watch.calls,
        helper_entry,
    })
}
/// Opt-in finite scheduled stream-read profile (no writes). The decoded
/// executable must use the existing private one-byte scratch ABI. Missing
/// responses or requests beyond the specified bound are inconclusive; the
/// model never supplies implicit EOF or calls a host descriptor.
pub fn model_linux_stream_elf(
    bytes: &[u8],
    fuel: u64,
    policy: StreamPolicy<'_>,
) -> Result<ElfStreamObservation, String> {
    if bytes.len() > 16 * 1024 * 1024 || fuel > 5_000_000 {
        return err("stream model budget exceeded (inconclusive)");
    }
    let (elf, _, stream, _, _) = model(
        bytes,
        fuel,
        Some(byte_memory::Memory::new(policy.allow_mmap_at_most)?),
        None,
        Some(byte_stdio::StreamEnvironment::new(policy)?),
        None,
        None,
    )?;
    let stream = stream.ok_or("missing stream observation")?;
    Ok(ElfStreamObservation {
        elf,
        reads: stream.reads,
    })
}

/// Opt-in finite variable-length bulk-read observation. Only exact remaining
/// positive reads into the one original exact-size mapped owner are
/// supported. A short transfer modifies only transferred bytes, and EOF or
/// error leaves the mapped bytes unchanged. No host reads or writes occur.
pub fn model_linux_bulk_stream_elf(
    bytes: &[u8],
    fuel: u64,
    policy: BulkStreamPolicy<'_>,
) -> Result<ElfBulkStreamObservation, String> {
    if bytes.len() > 16 * 1024 * 1024 || fuel > 5_000_000 {
        return err("bulk stream model budget exceeded (inconclusive)");
    }
    let (elf, _, _, bulk, _) = model(
        bytes,
        fuel,
        Some(byte_memory::Memory::new(policy.allow_mmap_at_most)?),
        None,
        None,
        Some(bulk_stdio::Environment::new(policy)?),
        None,
    )?;
    let bulk = bulk.ok_or("missing bulk stream observation")?;
    Ok(ElfBulkStreamObservation {
        elf,
        reads: bulk.reads,
        total: bulk.total,
    })
}

/// Opt-in isolated read-only file helper. All kernel outcomes are supplied
/// by an abstract policy; the binary and its path never access the host.
pub fn model_linux_file_elf(
    bytes: &[u8],
    fuel: u64,
    policy: FilePolicy<'_>,
) -> Result<ElfFileObservation, String> {
    if bytes.len() > 16 * 1024 * 1024 || fuel > 5_000_000 {
        return err("file model budget exceeded (inconclusive)");
    }
    let (elf, _, _, _, file) = model(
        bytes,
        fuel,
        Some(byte_memory::Memory::new(policy.allow_mmap_at_most)?),
        None,
        None,
        None,
        Some(file_io::Environment::new(policy)?),
    )?;
    let file = file.ok_or("missing file model observation")?;
    Ok(ElfFileObservation {
        elf,
        open: file.open,
        read: file.read,
        close: file.close,
        descriptors: file.descriptors,
    })
}

/// Internal fixture observation only: the sole relative path is input.txt
/// and all read and descriptor replies are supplied model values. No public
/// compiler admission, host file access or execution is implied.
#[doc(hidden)]
pub fn model_closed_file_validator_elf(
    bytes: &[u8],
    fuel: u64,
    policy: FileValidatorPolicy<'_>,
) -> Result<ElfFileValidatorObservation, String> {
    if bytes.len() > 16 * 1024 * 1024 || fuel > 5_000_000 {
        return err("file validator model budget exceeded (inconclusive)");
    }
    let (elf, _, _, _, file) = model(
        bytes,
        fuel,
        Some(byte_memory::Memory::new(policy.allow_mmap_at_most)?),
        None,
        None,
        None,
        Some(file_io::Environment::new_validator(policy)?),
    )?;
    file.ok_or("missing file validator observation")?
        .finish_validator(elf)
}

fn xmm_index(r: R) -> Result<usize, String> {
    if r >= R::XMM0 && r <= R::XMM15 {
        Ok(r as usize - R::XMM0 as usize)
    } else {
        err("unsupported vector register")
    }
}

type ModelRun<'a> = (
    ElfObservation,
    Option<byte_stdio::Environment>,
    Option<byte_stdio::StreamEnvironment<'a>>,
    Option<bulk_stdio::Environment<'a>>,
    Option<file_io::Environment<'a>>,
);

fn model<'a>(
    bytes: &'a [u8],
    fuel: u64,
    memory: Option<byte_memory::Memory>,
    stdio: Option<byte_stdio::Environment>,
    stream: Option<byte_stdio::StreamEnvironment<'a>>,
    bulk: Option<bulk_stdio::Environment<'a>>,
    file: Option<file_io::Environment<'a>>,
) -> Result<ModelRun<'a>, String> {
    model_observed(bytes, fuel, memory, stdio, stream, bulk, file, None)
}

#[doc(hidden)]
pub mod implicit_byte_owner;
#[doc(hidden)]
pub mod implicit_file_owner;
#[doc(hidden)]
pub mod stream_owner_cutpoints;

enum CallWatch<'w, 'p> {
    Byte(&'w mut ByteCallWatch),
    OwnByte(&'w mut own_byte_stdio_callback::Watch),
    Line(&'w mut line_stdio::LineCallWatch),
    Report(&'w mut line_report_stdio::ReportCallWatch),
    ClosedStreamFixture(&'w mut closed_stream_fixture::FixtureWatch),
    RepeatedStreamFixture(&'w mut repeated_stream_fixture::RepeatedWatch),
    ClosedResource(&'w mut closed_resource_fixture::Watch),
    ImplicitByteOwner(&'w mut implicit_byte_owner::Watch),
    ImplicitFileOwner(&'w mut implicit_file_owner::Watch),
    StreamOwner(&'w mut stream_owner_cutpoints::Watch),
    CanonicalMixed(&'w mut closed_resource_fixture::CanonicalMixedWatch),
    FilePrefixComposite(&'w mut file_prefix_composite::Watch),
    FileFold(&'w mut file_fold::Watch),
    OwnFoldCopy(&'w mut file_fold::OwnWatch<'p>),
    OwnRepeatedStream(&'w mut repeated_stream_fixture::OwnStreamWatch<'p>),
}

impl CallWatch<'_, '_> {
    fn entry(&self) -> u64 {
        match self {
            Self::Byte(watch) => watch.entry,
            Self::OwnByte(watch) => watch.entry,
            Self::Line(watch) => watch.entry,
            Self::Report(watch) => watch.entry,
            Self::ClosedStreamFixture(watch) => watch.init_entry,
            Self::RepeatedStreamFixture(watch) => watch.init_entry,
            Self::ClosedResource(watch) => watch.main_entry(),
            Self::ImplicitByteOwner(watch) => watch.entry(),
            Self::ImplicitFileOwner(watch) => watch.entry(),
            Self::StreamOwner(watch) => watch.entry(),
            Self::CanonicalMixed(watch) => watch.main_entry(),
            Self::FilePrefixComposite(watch) => watch.entry(),
            Self::FileFold(watch) => watch.entry(),
            Self::OwnFoldCopy(watch) => watch.entry(),
            Self::OwnRepeatedStream(watch) => watch.entry(),
        }
    }

    fn before(&mut self, cpu: &Cpu<'_>, instruction: &Instruction) -> Result<(), String> {
        match self {
            Self::OwnByte(watch) => watch.before(instruction),
            Self::Line(watch) => watch.before(cpu, instruction),
            Self::Report(watch) => watch.before(cpu, instruction),
            Self::ClosedStreamFixture(watch) => watch.before(cpu, instruction),
            Self::RepeatedStreamFixture(watch) => watch.before(cpu, instruction),
            Self::ClosedResource(watch) => watch.before(cpu, instruction),
            Self::ImplicitByteOwner(watch) => watch.before(cpu, instruction),
            Self::ImplicitFileOwner(watch) => watch.before(cpu, instruction),
            Self::StreamOwner(watch) => watch.before(cpu, instruction),
            Self::CanonicalMixed(watch) => watch.before(cpu, instruction),
            Self::FilePrefixComposite(watch) => watch.before(cpu, instruction),
            Self::FileFold(watch) => watch.before(cpu, instruction),
            Self::OwnFoldCopy(watch) => watch.before(cpu, instruction),
            Self::OwnRepeatedStream(watch) => watch.before(cpu, instruction),
            _ => Ok(()),
        }
    }

    fn entered(&mut self, cpu: &mut Cpu<'_>, instruction: &Instruction) -> Result<(), String> {
        match self {
            Self::Byte(watch) => watch.entered(cpu, instruction),
            Self::OwnByte(watch) => watch.entered(cpu, instruction),
            Self::Line(watch) => watch.entered(cpu, instruction),
            Self::Report(watch) => watch.entered(cpu, instruction),
            Self::ClosedStreamFixture(watch) => watch.entered(cpu, instruction),
            Self::RepeatedStreamFixture(watch) => watch.entered(cpu, instruction),
            Self::ClosedResource(watch) => watch.entered(cpu, instruction),
            Self::ImplicitByteOwner(watch) => watch.entered(cpu, instruction),
            Self::ImplicitFileOwner(watch) => watch.entered(cpu, instruction),
            Self::StreamOwner(watch) => watch.entered(cpu, instruction),
            Self::CanonicalMixed(watch) => watch.entered(cpu, instruction),
            Self::FilePrefixComposite(watch) => watch.entered(cpu, instruction),
            Self::FileFold(watch) => watch.entered(cpu, instruction),
            Self::OwnFoldCopy(watch) => watch.entered(cpu, instruction),
            Self::OwnRepeatedStream(watch) => watch.entered(cpu, instruction),
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn model_observed<'a>(
    bytes: &'a [u8],
    fuel: u64,
    mut memory: Option<byte_memory::Memory>,
    stdio: Option<byte_stdio::Environment>,
    stream: Option<byte_stdio::StreamEnvironment<'a>>,
    bulk: Option<bulk_stdio::Environment<'a>>,
    file: Option<file_io::Environment<'a>>,
    mut watch: Option<CallWatch<'_, '_>>,
) -> Result<ModelRun<'a>, String> {
    let image = Image::new(bytes, memory.as_mut())?;
    if let Some(watch) = &watch {
        image.instr(watch.entry())?;
        if image.entry == watch.entry() {
            return err("observed scalar helper cannot be the process entry");
        }
        if let CallWatch::RepeatedStreamFixture(fixture) = watch {
            for entry in [
                fixture.main_entry,
                fixture.step_entry,
                fixture.read_entry,
                fixture.write_entry,
            ] {
                image.instr(entry)?;
                if image.entry == entry {
                    return err("repeated fixture function cannot be process entry");
                }
            }
        }
        if let CallWatch::ClosedStreamFixture(fixture) = watch {
            image.instr(fixture.step_entry)?;
            image.instr(fixture.main_entry)?;
            if image.entry == fixture.step_entry || image.entry == fixture.main_entry {
                return err("observed fixture step cannot be the process entry");
            }
        }
        if let CallWatch::CanonicalMixed(resource) = watch {
            resource.validate_entries(&image)?;
        }
        if let CallWatch::ClosedResource(resource) = watch {
            resource.validate_entries(&image)?;
        }
        if let CallWatch::FilePrefixComposite(composite) = watch {
            composite.validate_entries(&image)?;
        }
        if let CallWatch::OwnFoldCopy(copy) = watch {
            copy.validate_entries(&image)?;
        }
        if let CallWatch::OwnRepeatedStream(copy) = watch {
            copy.validate_entries(&image)?;
        }
    }
    let mut cpu = Cpu {
        r: [Reg::default(); 16],
        stack: BTreeMap::new(),
        file_fold_window: None,
        mini_stack: None,
        fixture_result: None,
        repeated_state_slot: None,
        resource_frames: Vec::new(),
        memory,
        stdio,
        stream,
        bulk,
        file,
        xmm: [None; 16],
        flags: Flags::default(),
        ip: image.entry,
        image,
    };
    cpu.setreg(R::RSP, STACK_TOP)?;
    // Callee-saved registers initialized to one representative process state.
    for r in [R::RBP, R::RBX, R::R12, R::R13, R::R14, R::R15] {
        cpu.setreg(r, 0)?;
    }
    for steps in 0..fuel {
        let i = cpu.image.instr(cpu.ip)?;
        if let Some(watch) = watch.as_mut() {
            watch.before(&cpu, &i)?;
        }
        if let Some(window) = &cpu.file_fold_window {
            window.begin();
        }
        let exit = cpu
            .step(&i)
            .map_err(|e| format!("{e} at {:#x} ({:?})", i.ip(), i.mnemonic()))?;
        if let Some(CallWatch::FileFold(fold)) = watch.as_mut() {
            fold.accesses(&cpu, &i)?;
        }
        if let Some(CallWatch::OwnFoldCopy(copy)) = watch.as_mut() {
            copy.accesses(&cpu, &i)?;
        }
        if let Some(CallWatch::OwnRepeatedStream(copy)) = watch.as_mut() {
            copy.accesses(&cpu, &i)?;
        }
        if exit.is_none()
            && let Some(watch) = watch.as_mut()
        {
            watch.entered(&mut cpu, &i)?;
        }
        if let Some(exit_arg) = exit {
            if let Some(CallWatch::ImplicitFileOwner(implicit)) = &watch {
                implicit.finish(&cpu, exit_arg)?;
            }
            if let Some(CallWatch::ImplicitByteOwner(implicit)) = &watch {
                implicit.finish(&cpu, exit_arg)?;
            }
            if let Some(CallWatch::FileFold(fold)) = &watch {
                fold.finish(&cpu, exit_arg)?;
            }
            if let Some(CallWatch::OwnFoldCopy(copy)) = &watch {
                copy.finish(&cpu, exit_arg)?;
            }
            if let Some(CallWatch::OwnRepeatedStream(copy)) = &watch {
                copy.finish()?;
            }
            if let Some(CallWatch::FilePrefixComposite(composite)) = &watch {
                composite.finish(&cpu, exit_arg)?;
            }
            if let Some(file) = &cpu.file {
                file.finish()?;
                if cpu
                    .memory
                    .as_ref()
                    .is_some_and(|memory| memory.has_live_maps())
                {
                    return err("file profile ended with live allocation mappings");
                }
            }
            return Ok((
                ElfObservation {
                    exit: exit_arg as u8,
                    exit_arg,
                    instructions: steps + 1,
                },
                cpu.stdio,
                cpu.stream,
                cpu.bulk,
                cpu.file,
            ));
        }
    }
    err("x86 instruction budget exhausted (inconclusive)")
}

#[cfg(test)]
mod heap_map_sign_conditions {
    use super::*;
    fn cpu(memory: Option<byte_memory::Memory>) -> Cpu<'static> {
        Cpu {
            image: Image {
                entry: 0,
                byte_profile: memory.is_some(),
                code: vec![],
                readonly: vec![],
            },
            r: [Reg::default(); 16],
            stack: BTreeMap::new(),
            file_fold_window: None,
            mini_stack: None,
            fixture_result: None,
            repeated_state_slot: None,
            resource_frames: vec![],
            memory,
            stdio: None,
            stream: None,
            bulk: None,
            file: None,
            xmm: [None; 16],
            flags: Flags::default(),
            ip: 0,
        }
    }
    fn ins(bytes: &[u8]) -> Instruction {
        Decoder::with_ip(64, bytes, 0x1000, DecoderOptions::NONE).decode()
    }
    #[test]
    fn map_js_jns_use_actual_sign_flag_not_signed_overflow_comparison() {
        let mut c = cpu(Some(
            byte_memory::Memory::new_heap_map_fixture(&[]).unwrap(),
        ));
        let js = ins(&[0x78, 0x05]);
        let jns = ins(&[0x79, 0x05]);
        let test = ins(&[0x48, 0x85, 0xc0]);
        assert!(c.step(&js).is_err()); // unknown SF is not guessed
        for (v, negative) in [
            (0, false),
            (9, false),
            (u64::MAX, true),
            ((1u64 << 63), true),
        ] {
            c.setreg(R::RAX, v).unwrap();
            c.step(&test).unwrap();
            c.step(&js).unwrap();
            assert_eq!(c.ip, if negative { 0x1007 } else { 0x1002 });
            c.step(&jns).unwrap();
            assert_eq!(c.ip, if negative { 0x1002 } else { 0x1007 });
        }
        // MAX signed + 1 wraps to the sign-bit pattern while OF is true.
        // JS must take; JL (SF xor OF) must not.
        c.setreg(R::RAX, i64::MAX as u64).unwrap();
        c.step(&ins(&[0x48, 0x83, 0xc0, 0x01])).unwrap();
        assert_eq!((c.flags.sf, c.flags.of), (Some(true), Some(true)));
        c.step(&js).unwrap();
        assert_eq!(c.ip, 0x1007);
        c.step(&ins(&[0x7c, 0x05])).unwrap();
        assert_eq!(c.ip, 0x1002);
        c.step(&jns).unwrap();
        assert_eq!(c.ip, 0x1002);
    }
    #[test]
    fn heap_map_adc_exhaustive_byte_carry_and_flags() {
        let mut c = cpu(Some(
            byte_memory::Memory::new_heap_map_fixture(&[]).unwrap(),
        ));
        let adc = ins(&[0x10, 0xd8]); // adc al, bl
        assert_eq!(adc.mnemonic(), M::Adc);
        c.setreg(R::RAX, 0x1234).unwrap();
        c.setreg(R::RBX, 0).unwrap();
        assert!(c.step(&adc).is_err());
        assert_eq!(c.reg(R::RAX).unwrap(), 0x1234);
        for a in 0u16..=255 {
            for b in 0u16..=255 {
                for carry in [false, true] {
                    c.setreg(R::RAX, 0x1234_5678_9abc_de00 | u64::from(a))
                        .unwrap();
                    c.setreg(R::BL, u64::from(b)).unwrap();
                    c.flags.cf = Some(carry);
                    c.step(&adc).unwrap();
                    let expected = a + b + u16::from(carry);
                    let low = expected as u8;
                    let signed = (a as i8 as i16) + (b as i8 as i16) + i16::from(carry);
                    assert_eq!(
                        c.reg(R::RAX).unwrap(),
                        0x1234_5678_9abc_de00 | u64::from(low)
                    );
                    assert_eq!(c.flags.cf, Some(expected >= 256));
                    assert_eq!(c.flags.of, Some(!(-128..=127).contains(&signed)));
                    assert_eq!(c.flags.sf, Some(low >= 128));
                    assert_eq!(c.flags.zf, Some(low == 0));
                }
            }
        }
    }

    #[test]
    fn heap_map_adc_widths_immediates_and_legacy_denial() {
        let mut c = cpu(Some(
            byte_memory::Memory::new_heap_map_fixture(&[]).unwrap(),
        ));
        // adc ax/eax/rax, -1 (sign-extended imm8)
        for (opcode, a, initial_cf, expected, flags) in [
            (
                &[0x66, 0x83, 0xd0, 0xff][..],
                0xffff_ffff_ffff_0000,
                true,
                0xffff_ffff_ffff_0000,
                (true, false, false, true),
            ),
            (
                &[0x83, 0xd0, 0xff][..],
                u64::MAX,
                false,
                0xffff_fffe,
                (true, false, true, false),
            ),
            (
                &[0x48, 0x83, 0xd0, 0xff][..],
                0x8000_0000_0000_0000,
                false,
                i64::MAX as u64,
                (true, true, false, false),
            ),
            (
                &[0x48, 0x83, 0xd0, 0x00][..],
                i64::MAX as u64,
                true,
                0x8000_0000_0000_0000,
                (false, true, true, false),
            ),
            (
                &[0x48, 0x83, 0xd0, 0x00][..],
                u64::MAX,
                true,
                0,
                (true, false, false, true),
            ),
        ] {
            c.setreg(R::RAX, a).unwrap();
            c.flags.cf = Some(initial_cf);
            c.step(&ins(opcode)).unwrap();
            assert_eq!(c.reg(R::RAX).unwrap(), expected);
            assert_eq!(
                (c.flags.cf, c.flags.of, c.flags.sf, c.flags.zf),
                (Some(flags.0), Some(flags.1), Some(flags.2), Some(flags.3))
            );
        }
        for memory in [None, Some(byte_memory::Memory::new(64).unwrap())] {
            let mut c = cpu(memory);
            c.setreg(R::RAX, 0).unwrap();
            c.flags.cf = Some(true);
            assert!(c.step(&ins(&[0x48, 0x83, 0xd0, 0x00])).is_err());
        }
    }

    #[test]
    fn map_js_does_not_widen_legacy_scalar_or_byte_profile() {
        for memory in [None, Some(byte_memory::Memory::new(64).unwrap())] {
            let mut c = cpu(memory);
            c.setreg(R::RAX, u64::MAX).unwrap();
            c.step(&ins(&[0x48, 0x85, 0xc0])).unwrap();
            assert!(c.step(&ins(&[0x78, 0x05])).is_err());
        }
    }
}
