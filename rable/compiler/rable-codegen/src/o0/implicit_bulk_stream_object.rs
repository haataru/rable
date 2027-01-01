//! A source-bound ET_REL stage for the canonical bounded bulk reader.
//! Builds only the caller object, with its runtime calls still unresolved.
//! No chosen runtime, linked image, machine result, or publication is implied.
use super::implicit_bulk_stream_reloc::Candidate;
use rable_logic::VerifiedBulkStreamLoop;

/// Opaque caller object bound to the exact original checked proof. Its
/// construction has no filesystem or host-execution effects.
pub struct OwnBulkStreamObject<'p> {
    candidate: Candidate<'p>,
}

impl OwnBulkStreamObject<'_> {
    /// Immutable x86-64 ELF relocatable object, not an executable.
    pub fn bytes(&self) -> &[u8] {
        self.candidate.object()
    }

    /// Check a retained copy against the original proof and all object
    /// bytes, including text, relocation entries, names, and metadata.
    pub fn check_readback(
        &self,
        original: &VerifiedBulkStreamLoop,
        readback: &[u8],
    ) -> Result<(), String> {
        self.candidate.check(original)?;
        if readback != self.bytes() {
            return Err("bulk stream ET_REL readback differs from source-bound object".into());
        }
        Ok(())
    }
}

/// Compile this proof's own controller. A failure is an error, never a
/// request to try the scalar stream, byte owner, or legacy backend.
pub fn compile_experimental_own_bulk_stream_object(
    original: &VerifiedBulkStreamLoop,
) -> Result<OwnBulkStreamObject<'_>, String> {
    Ok(OwnBulkStreamObject {
        candidate: Candidate::build(original)?,
    })
}
