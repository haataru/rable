use rable_logic::VerifiedByteBuffer;

/// Exact original implicit ByteBuffer support-object configuration selected
/// by the verified source before machine emission. This does not claim
/// support for arbitrary old sources or give executable authority.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OwnO0OriginalByteModelMode {
    Plain,
    PlainIo,
    Utf8,
    Utf8Append,
    BulkOnly,
    PureIo,
    Utf8Io,
    BulkIo,
    Utf8AppendIo,
}

/// Finite data-only comparison of one internally held, subsequently
/// removed original-linked image. Counts include complete and intentionally
/// missing responses; no image, path, executable authority or theorem of
/// arbitrary runtime/linker behavior is contained in this value.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct OwnO0OriginalByteModelReport {
    pub mode: OwnO0OriginalByteModelMode,
    pub complete_histories: usize,
    pub missing_histories: usize,
    pub deterministic_policy_rows: usize,
    pub runtime_calls: usize,
    pub storage_writes: usize,
    pub storage_releases: usize,
    pub utf8_true_calls: usize,
    pub utf8_false_calls: usize,
    pub completed_instructions: u64,
    pub support_functions: usize,
    pub relative_text_relocations: usize,
    pub absolute_text_relocations: usize,
    pub signed_absolute_text_relocations: usize,
    pub state_bytes: u64,
    pub original_unwind_references: usize,
    pub semantic_alignment_gaps: usize,
}

/// Model a verified original implicit ByteBuffer program within the
/// existing finite observer envelope. This performs internal compiler
/// support-object linking and independent CPU/source/policy correspondence;
/// the private image is checked and cleaned up before this returns.
/// No program is launched. Errors never select another backend.
pub fn model_own_original_byte_buffer(
    proof: &VerifiedByteBuffer,
) -> Result<OwnO0OriginalByteModelReport, String> {
    crate::o0::implicit_byte_owner_threshold_link::full_effects::original_model::runtime_binding::summary(proof)
}
