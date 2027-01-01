use super::*;

// Private sealed data behind the optional opaque nonpublishable handle. Captured original ELF bytes are
// obtained from one inode after the accepted source/CPU/policy gate, with
// independent compiler support object and caller metadata seals. This is
// not an executable artifact or full linker/unwind theorem; no raw data
// leaves the module, and none of these methods can link/launch on replay.
pub(super) struct Parts<'p> {
    pub(super) candidate: Candidate<'p>,
    pub(super) mode: Mode,
    pub(super) buffer: Option<Vec<u8>>,
    pub(super) buffer_seal: Option<Vec<u8>>,
    pub(super) io: Option<Vec<u8>>,
    pub(super) io_seal: Option<Vec<u8>>,
    pub(super) image_seal: Vec<u8>,
    pub(super) held: Retained,
}

pub(super) struct Artifact<'p> {
    proof: &'p VerifiedByteBuffer,
    mode: Mode,
    candidate: Candidate<'p>,
    caller_seal: Vec<u8>,
    buffer: Option<Vec<u8>>,
    buffer_seal: Option<Vec<u8>>,
    io: Option<Vec<u8>>,
    io_seal: Option<Vec<u8>>,
    image: Vec<u8>,
    image_seal: Vec<u8>,
    report: Report<'p>,
    facts: Facts,
}

pub(super) fn capture<'p>(
    prepared: Prepared<'p>,
    parts: Parts<'p>,
    facts: Facts,
    actual: ActualSummary,
) -> R<Artifact<'p>> {
    let proof = prepared.proof;
    prepared.check(proof)?;
    if facts.mode != parts.mode || Mode::select(&prepared.plan.payload().needs)? != parts.mode {
        return Err(err("sealed original capture mode differs"));
    }
    parts.held.check()?;
    let image = parts.held.bytes.clone();
    if image != parts.image_seal || parts.buffer != parts.buffer_seal || parts.io != parts.io_seal {
        return Err(err("sealed original capture data differs"));
    }
    // The initial HeldBinding check already compared fresh code generation
    // and all source/caller/support/loader evidence, before and after the
    // actual same-inode CPU and policy comparison.
    let caller_seal = parts.candidate.object().to_vec();
    let former_path = parts.held.path.clone();
    let report = finish_report(prepared, parts.held, actual)?;
    if !matches!(std::fs::symlink_metadata(&former_path), Err(e) if e.kind()==std::io::ErrorKind::NotFound)
    {
        return Err(err("sealed original capture private image cleanup differs"));
    }
    let result = Artifact {
        proof,
        mode: parts.mode,
        candidate: parts.candidate,
        caller_seal,
        buffer: parts.buffer,
        buffer_seal: parts.buffer_seal,
        io: parts.io,
        io_seal: parts.io_seal,
        image,
        image_seal: parts.image_seal,
        report,
        facts,
    };
    result.check_data(proof, &Prepared::new(proof)?)?;
    Ok(result)
}

impl<'p> Artifact<'p> {
    fn stage(proof: &'p VerifiedByteBuffer) -> R<Self> {
        let prepared = Prepared::new(proof)?;
        prepared.check(proof)?;
        let mode = Mode::select(&prepared.plan.payload().needs)?;
        if mode == Mode::PureIo {
            return pure_io_binding::HeldPureIo::stage(&prepared)?.capture(prepared);
        }
        let bound = HeldBinding::stage(&prepared)?;
        let facts = bound.check(&prepared)?;
        let actual = observe_held(
            &prepared,
            &bound.candidate,
            &bound.held,
            #[cfg(test)]
            &mut Negatives::default(),
        )?;
        if bound.check(&prepared)? != facts {
            return Err(err("sealed original same held data differs"));
        }
        capture(
            prepared,
            Parts {
                candidate: bound.candidate,
                mode: bound.mode,
                buffer: Some(bound.buffer),
                buffer_seal: Some(bound.original_buffer),
                io: bound.io,
                io_seal: bound.original_io,
                image_seal: bound.image_seal,
                held: bound.held,
            },
            facts,
            actual,
        )
    }

    fn seals(&self) -> R<()> {
        if self.image != self.image_seal
            || self.candidate.object() != self.caller_seal.as_slice()
            || self.buffer != self.buffer_seal
            || self.io != self.io_seal
        {
            return Err(err(
                "sealed original retained image/caller/support data differs",
            ));
        }
        Ok(())
    }

    // Crucially no Candidate::build/check or machine::emit here: re-derive
    // only source semantics, validate the original stored ET_REL and actual
    // linked caller and support bodies against the initial captured data.
    fn check_data(&self, proof: &VerifiedByteBuffer, prepared: &Prepared<'_>) -> R<Facts> {
        if !std::ptr::eq(self.proof, proof)
            || !std::ptr::eq(prepared.proof, proof)
            || Mode::select(&prepared.plan.payload().needs)? != self.mode
        {
            return Err(err("sealed original detached proof/mode differs"));
        }
        self.seals()?;
        prepared.check(proof)?;
        self.report.check_source(proof)?;
        self.candidate.check_stored(proof)?;
        self.candidate
            .validate_fixed_runtime_bound(self.buffer.as_deref(), self.io.as_deref())?;
        self.candidate.bind_linked_image_bound(&self.image)?;
        let facts = if self.mode == Mode::PureIo {
            if self.buffer.is_some() {
                return Err(err("sealed original bufferless support differs"));
            }
            pure_io_binding::bind_correspondence(
                &self.candidate,
                self.io.as_deref().ok_or_else(|| err("sealed IO absent"))?,
                &self.image,
            )?
        } else {
            bind_data_correspondence(
                &self.candidate,
                self.mode,
                self.buffer
                    .as_deref()
                    .ok_or_else(|| err("sealed buffer absent"))?,
                self.io.as_deref(),
                &self.image,
            )?
        };
        if facts != self.facts {
            return Err(err("sealed original retained runtime/loader facts differ"));
        }
        Ok(facts)
    }

    fn replay(&self, proof: &VerifiedByteBuffer) -> R<ActualSummary> {
        if !std::ptr::eq(self.proof, proof) {
            return Err(err("sealed original detached proof"));
        }
        // Rebuild only independent source history/policy catalogue. This
        // replay path has no file handle, path, producer/linker or runtime
        // compiler, and checks the same immutable bytes before/after each row.
        let prepared = Prepared::new(proof)?;
        let before = self.check_data(proof, &prepared)?;
        let actual = observe_image(
            &prepared,
            &self.candidate,
            &self.image,
            || self.seals(),
            #[cfg(test)]
            &mut Negatives::default(),
        )?;
        if actual != self.report.actual || self.check_data(proof, &prepared)? != before {
            return Err(err("sealed original replay report/runtime facts differ"));
        }
        Ok(actual)
    }
}

/// Opaque original ByteBuffer model replay handle. The retained original
/// compiler-generated data is private; absent the separate nonexecuting
/// publication opt-in, this type is nonpublishable. It has
/// deliberately no bytes, path, executable, conversion, Clone or Debug API.
/// The original verified proof remains borrowed for the handle's lifetime.
#[cfg(feature = "own-o0-original-byte-replay")]
pub struct OwnO0OriginalByteModelArtifact<'p> {
    inner: Artifact<'p>,
}

#[cfg(feature = "own-o0-original-byte-replay")]
impl OwnO0OriginalByteModelArtifact<'_> {
    /// Re-evaluate the exact retained data with the original proof and
    /// return only finite model correspondence counts. Does not emit, link,
    /// compile a runtime, access a file, or launch any generated program.
    pub fn replay(&self, proof: &VerifiedByteBuffer) -> R<crate::OwnO0OriginalByteModelReport> {
        let actual = self.inner.replay(proof)?;
        checked_summary(self.inner.mode, &actual, &self.inner.facts)
    }
}

/// Capture one exact verified original ByteBuffer artifact privately,
/// checking source, support objects, caller, model histories and policy
/// rows against the one held original image, then closing its private inode.
/// No path or executable is returned. Existing bounds are unchanged.
#[cfg(feature = "own-o0-original-byte-replay")]
pub fn capture_own_original_byte_model(
    proof: &VerifiedByteBuffer,
) -> R<OwnO0OriginalByteModelArtifact<'_>> {
    Ok(OwnO0OriginalByteModelArtifact {
        inner: Artifact::stage(proof)?,
    })
}

#[test]
fn original_byte_sealed_same_image_replay_all_nine_modes_no_producer_no_launch() {
    let cases = [
        (Mode::Plain, Case::Closed.source(), 2, 1, 2),
        (
            Mode::PlainIo,
            Case::IoWithEmptyOwner.source(),
            514,
            257,
            1032,
        ),
        (Mode::Utf8, Case::OwningResult.source(), 2, 1, 2),
        (Mode::Utf8Append, utf8_append_source(), 6, 5, 2),
        (Mode::BulkOnly, Case::Append.source(), 6, 5, 2),
        (
            Mode::PureIo,
            include_str!("../../../rable-mir/tests/fixtures/stdio/echo-byte.rb").into(),
            514,
            257,
            516,
        ),
        (Mode::Utf8Io, utf8_io_metadata::source(), 514, 257, 1032),
        (Mode::BulkIo, bulk_io_metadata::source(), 12, 11, 1032),
        (
            Mode::Utf8AppendIo,
            utf8_append_io_metadata::source(),
            12,
            11,
            1032,
        ),
    ];
    for (mode, source, full, missing, policies) in cases {
        let proof = source_proof(&source);
        let artifact = Artifact::stage(&proof).unwrap();
        assert_eq!(artifact.mode, mode);
        let actual = artifact.replay(&proof).unwrap();
        assert_eq!(actual, artifact.report.actual);
        assert_eq!(
            (actual.complete, actual.missing, actual.policies),
            (full, missing, policies)
        );
        // Replay the very same byte slice with fresh source evidence.
        assert_eq!(artifact.replay(&proof).unwrap(), actual);
        println!(
            "sealed original {mode:?}: {full}+{missing} histories, {policies} policies; same exact image replay twice after cleanup"
        );
    }
}

#[test]
fn original_byte_sealed_replay_rejects_detached_proof_report_equal_result_image_and_support_no_launch()
 {
    let source = Case::OwningResult.source();
    let proof = source_proof(&source);
    let other = source_proof(&source.replace("255", "254"));
    let mut a = Artifact::stage(&proof).unwrap();
    let b = Artifact::stage(&other).unwrap();
    assert_eq!(
        proof.observed_normal_observations(),
        other.observed_normal_observations()
    );
    assert_eq!(a.report.rows, b.report.rows);
    assert_ne!(a.report.histories, b.report.histories);
    assert_ne!(a.image, b.image);
    assert!(a.replay(&proof.clone()).is_err());
    assert!(a.replay(&other).is_err());
    let expected = a.replay(&proof).unwrap();
    assert!(b.replay(&other).is_ok());

    a.report.actual.runtime_calls += 1;
    assert!(
        a.replay(&proof)
            .unwrap_err()
            .contains("replay report/runtime facts")
    );
    a.report.actual.runtime_calls -= 1;
    // Transfer one counted instruction between distinct deterministic
    // policies. Preserve the aggregate, all returns, IO, source facts,
    // support, image and policy identities. Fresh same-image replay must
    // still reject the forged per-policy terminal evidence.
    a.report.actual.deterministic[0].terminal.elf.instructions += 1;
    a.report.actual.deterministic[1].terminal.elf.instructions -= 1;
    assert!(
        a.replay(&proof)
            .unwrap_err()
            .contains("replay report/runtime facts")
    );
    a.report.actual.deterministic[0].terminal.elf.instructions -= 1;
    a.report.actual.deterministic[1].terminal.elf.instructions += 1;
    assert_eq!(a.replay(&proof).unwrap(), expected);
    a.report.rows.swap(0, 1);
    assert!(a.replay(&proof).is_err());
    a.report.rows.swap(0, 1);
    let old_histories = std::mem::replace(&mut a.report.histories, b.report.histories.clone());
    assert!(a.replay(&proof).is_err());
    a.report.histories = old_histories;
    a.facts.relative += 1;
    assert!(a.replay(&proof).is_err());
    a.facts.relative -= 1;

    let old_image = std::mem::replace(&mut a.image, b.image.clone());
    assert!(
        a.replay(&proof)
            .unwrap_err()
            .contains("retained image/caller/support data differs")
    );
    // Same-result different program, even after coordinated byte-seal
    // substitution, cannot match retained original caller code.
    let old_seal = std::mem::replace(&mut a.image_seal, b.image_seal.clone());
    assert!(
        a.replay(&proof)
            .unwrap_err()
            .contains("linked nonrelocated body differs")
    );
    a.image = old_image;
    a.image_seal = old_seal;
    a.caller_seal[0] ^= 1;
    assert!(a.replay(&proof).is_err());
    a.caller_seal[0] ^= 1;

    let orig = Elf::parse(a.buffer.as_deref().unwrap()).unwrap();
    let linked = Elf::parse(a.image.as_slice()).unwrap();
    let state = orig
        .symbols()
        .find(|s| s.kind() == SymbolKind::Data && s.name().is_ok_and(|n| n.ends_with("STATE")))
        .unwrap();
    let raw_at = symbol_offset(&orig, state.name().unwrap()) + 512;
    let linked_at = symbol_offset(&linked, state.name().unwrap()) + 512;
    a.buffer.as_mut().unwrap()[raw_at] ^= 1;
    assert!(a.replay(&proof).is_err());
    // Paired runtime support and corresponding data mutation with all
    // mutable copies replaced still fails the independent STATE spec.
    a.buffer_seal.as_mut().unwrap()[raw_at] ^= 1;
    a.image[linked_at] ^= 1;
    a.image_seal[linked_at] ^= 1;
    assert!(a.replay(&proof).unwrap_err().contains("STATE"));
    a.buffer.as_mut().unwrap()[raw_at] ^= 1;
    a.buffer_seal.as_mut().unwrap()[raw_at] ^= 1;
    a.image[linked_at] ^= 1;
    a.image_seal[linked_at] ^= 1;
    let detached = detached_section(&a.image, ".text");
    let old_image = std::mem::replace(&mut a.image, detached.clone());
    let old_seal = std::mem::replace(&mut a.image_seal, detached);
    assert!(
        a.replay(&proof)
            .unwrap_err()
            .contains("section file-range/loader identity")
    );
    a.image = old_image;
    a.image_seal = old_seal;
    assert_eq!(a.replay(&proof).unwrap(), expected);
}

#[cfg(all(test, feature = "own-o0-original-byte-publication-metadata"))]
#[path = "implicit_byte_owner_publication_metadata.rs"]
mod publication_metadata;

#[cfg(feature = "own-o0-original-byte-nonexec-publication")]
#[path = "implicit_byte_owner_nonexec_publication.rs"]
mod nonexec_publication;
#[cfg(feature = "own-o0-original-byte-nonexec-publication")]
pub use nonexec_publication::OwnO0ByteOutputDirectory;

#[cfg(feature = "own-o0-original-byte-build")]
pub use nonexec_publication::{OwnO0OriginalByteBuildArtifact, prepare_own_original_byte_build};

#[cfg(feature = "own-o0-original-file-nonexec-publication")]
pub(crate) use nonexec_publication::publish_selected_file_data;

#[cfg(any(
    feature = "own-o0-original-file-build",
    feature = "own-o0-original-file-combined-build"
))]
pub(crate) use nonexec_publication::publish_restricted_file_build;
