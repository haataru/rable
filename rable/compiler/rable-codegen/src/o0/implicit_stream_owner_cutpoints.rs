//! Independent source snapshots vs actual decoded caller slot/mapping snapshots.
//! Retained original fixtures and existing exact threshold comparator are
//! unchanged; no process launch, widened bound or universal schedule claim.
use super::*;
use rable_semantics::{
    stream_loop_reference::{self as source, OwnerBoundary as E, Prefix},
    stream_machine::{self, Point as P, Snapshot},
};

fn probes(c: &Candidate<'_>) -> R<Vec<(usize, P)>> {
    let packets = &c.emission().body.packets;
    let packet = |b, i| -> R<_> {
        let mut found = packets
            .iter()
            .filter(|p| p.block == b && p.statement == Some(i));
        let p = found.next().ok_or("stream source packet absent")?;
        if found.next().is_some() {
            return Err(err("duplicate stream source packet"));
        }
        Ok(p)
    };
    Ok(vec![
        (packet(0, 0)?.end, P::Empty),
        (packet(0, 1)?.end, P::Reserved),
        (packet(2, 0)?.start, P::Header),
        (packet(3, 0)?.start, P::Request),
        (packet(3, 0)?.end, P::Read),
        (packet(4, 0)?.end, P::Push),
        (packet(7, 1)?.start, P::BeforeRelease),
        (packet(7, 1)?.end, P::Released),
        (packet(8, 0)?.start, P::BeforeRelease),
        (packet(8, 0)?.end, P::Released),
    ])
}
type History = Vec<(E, Option<Prefix>)>;
fn compare_owner(n: u64, expected: &History, actual: &[Snapshot]) -> R<()> {
    if actual.len() != expected.len() {
        return Err(err("owner cutpoint count differs"));
    }
    let mut token = None;
    let mut base = None;
    let mut completed = 0;
    for ((event, prefix), snap) in expected.iter().zip(actual) {
        let point = match event {
            E::Empty => P::Empty,
            E::Reserved { granted } => {
                if snap.words[1] != Some(u64::from(*granted)) {
                    return Err(err("actual reserve status differs"));
                }
                P::Reserved
            }
            E::Header { rank } => {
                if snap.words[2] != n.checked_sub(*rank) {
                    return Err(err("actual ranked attempts differ"));
                }
                P::Header
            }
            E::Request { index } => {
                if snap.words[2] != Some(*index) {
                    return Err(err("actual request attempts differ"));
                }
                P::Request
            }
            E::Missing { index } => {
                if snap.words[2] != Some(*index) {
                    return Err(err("missing read incremented attempts"));
                }
                P::PendingRead
            }
            E::Read { index, reply } => {
                if snap.words[2] != Some(*index)
                    || snap.words[4] != Some(u64::from(reply.status))
                    || (reply.status == 0 && snap.words[3] != Some(u64::from(reply.byte)))
                {
                    return Err(err("actual scalar read local results differ"));
                }
                completed += 1;
                P::Read
            }
            E::Pushed { index, byte } => {
                if snap.words[2] != index.checked_add(1)
                    || snap.words[3] != Some(u64::from(*byte))
                    || snap.words[6] != Some(1)
                {
                    return Err(err("actual scalar push/increment differs"));
                }
                P::Push
            }
            E::BeforeRelease(exit) => {
                if *exit != source::Exit::AllocationDenied
                    && (snap.words[7] != prefix.as_ref().map(|p| p.bytes.len() as u64)
                        || snap.words[2] != Some(completed as u64))
                {
                    return Err(err("actual final len or attempted reads differs"));
                }
                P::BeforeRelease
            }
            E::Released => P::Released,
        };
        if snap.point != point || snap.completed != completed {
            return Err(err("actual cutpoint/read chronology differs"));
        }
        match (prefix, &snap.mapping, snap.words[0]) {
            (Some(p), Some((address, bytes)), Some(t))
                if p.capacity > 0 && t > 0 && t <= i64::MAX as u64 =>
            {
                if bytes.len() as u64 != p.capacity
                    || bytes.get(..p.bytes.len()) != Some(p.bytes.as_slice())
                    || bytes[p.bytes.len()..].iter().any(|b| *b != 0)
                    || token.is_some_and(|old| old != t)
                    || base.is_some_and(|old| old != *address)
                {
                    return Err(err("actual owner token/base/mapped prefix/suffix differs"));
                }
                token = Some(t);
                base = Some(*address);
            }
            (Some(p), None, Some(0)) if p.capacity == 0 && p.bytes.is_empty() => (),
            (None, None, Some(0)) if *event == E::Released => (),
            _ => return Err(err("actual live owner/mapping correspondence differs")),
        }
    }
    Ok(())
}

#[cfg(test)]
use rable_semantics::byte_vec::ReleaseOutcome;
#[test]
fn actual_own_o0_scalar_stream_owner_cutpoints_fixed_rows() {
    const SOURCE: &str =
        include_str!("../../../rable-mir/tests/fixtures/byte-buffer/bounded-stream-loop.rb");
    let buffer = crate::buffer_link::compile_buffer_runtime(false, false).unwrap();
    let io = crate::io_link::compile_runtime().unwrap();
    let mut completed = 0;
    let mut missing = 0;
    let mut mutated = 0;
    for n in [0, 1, 7, 64] {
        let ast = rable_syntax::parse(&SOURCE.replace(" 64", &format!(" {n}"))).unwrap();
        let original = rable_mir::stream_loop::lower_source(&ast).unwrap();
        let proof = rable_logic::verify_bounded_stream(&original).unwrap();
        let c = Candidate::build(&proof).unwrap();
        let probes = probes(&c).unwrap();
        let retained = Retained::link(&c, &buffer, &io).unwrap();
        let missing_error = missing_error(&retained.bytes).unwrap();
        for row in reference_rows(&proof).unwrap() {
            retained.check().unwrap();
            let mut expected = vec![];
            let report = source::observe_checked_stream(
                proof.plan(),
                source::Schedule {
                    reserve: row.reserve,
                    reads: &row.reads,
                    release: ReleaseOutcome::Released,
                },
                65_536,
                &mut |event, prefix| expected.push((event, prefix.cloned())),
            )
            .unwrap();
            assert_eq!(report, row.report);
            let reads: Vec<_> = row.reads.iter().copied().map(stdin).collect();
            let (result, snapshots) = stream_machine::scalar(
                &retained.bytes,
                FUEL,
                StreamPolicy {
                    reads: &reads,
                    max_reads: n,
                    allow_mmap_at_most: if row.reserve == ReserveOutcome::Available {
                        n
                    } else {
                        0
                    },
                },
                &probes,
            )
            .unwrap();
            compare(&row, &result, &missing_error).unwrap();
            compare_owner(n, &expected, &snapshots).unwrap_or_else(|why| {
                panic!("{why}; bound={n}, completion={:?}", row.report.completion)
            });
            if let Some(i) = snapshots.iter().position(|s| s.mapping.is_some()) {
                let mut wrong = snapshots.clone();
                wrong[i].mapping.as_mut().unwrap().1[0] ^= 1;
                assert!(compare_owner(n, &expected, &wrong).is_err());
                mutated += 1;
            }
            if result.is_ok() {
                completed += 1;
            } else {
                missing += 1;
                let mut wrong = snapshots;
                wrong.last_mut().unwrap().completed += 1;
                assert!(compare_owner(n, &expected, &wrong).is_err());
            }
            retained.check().unwrap();
        }
        c.bind_linked_image(&retained.bytes).unwrap();
    }
    assert_eq!((completed, missing), (152, 72));
    assert!(mutated > 0);
}

#[cfg(feature = "own-o0-scalar-stream-model")]
mod normal {
    use super::*;
    use crate::OwnO0Error;
    use crate::o0::typed_vector_runtime_binding::{
        RuntimeCorrespondence, bind_scalar_stream_runtime, bind_startup,
    };
    use rable_logic::VerifiedStreamLoop;
    use rable_semantics::byte_vec::{ReleaseOutcome, ReserveOutcome};

    /// Only the two ordinary reservation choices of the original proof.
    #[derive(Clone, Copy, Debug, Eq, PartialEq)]
    pub enum OwnO0ScalarStreamReserve {
        Available,
        Denied,
    }

    /// Explicit finite model replies. Bytes are abstract stdin responses,
    /// never read from a host descriptor. The original owner release is the
    /// normal Released outcome; absent reads are typed incomplete evidence.
    #[derive(Clone, Debug, Eq, PartialEq)]
    pub struct OwnO0ScalarStreamPolicy {
        pub reserve: OwnO0ScalarStreamReserve,
        pub reads: Vec<source::ReadOutcome>,
    }

    /// Source/decoded value correspondence for one retained response prefix.
    /// No linked machine image, path, runtime object or launch capability
    /// is retained or exposed. This is not a universal proof or artifact.
    #[derive(Debug)]
    pub struct OwnO0ScalarStreamModelReport<'proof> {
        proof: &'proof VerifiedStreamLoop,
        policy: OwnO0ScalarStreamPolicy,
        source: source::Report,
        cutpoints: usize,
        runtime: RuntimeCorrespondence,
    }

    impl OwnO0ScalarStreamModelReport<'_> {
        pub fn policy(&self) -> &OwnO0ScalarStreamPolicy {
            &self.policy
        }
        /// Actual decoded owner and caller cutpoints were compared to this
        /// exact source report. A prefix on missing read is still live.
        pub fn source_report(&self) -> &source::Report {
            &self.source
        }
        pub fn compared_cutpoints(&self) -> usize {
            self.cutpoints
        }
        /// Exact correspondence of original compiler-owned runtime object
        /// text/relocations and loaded STATE. Order: functions, PC32 text,
        /// absolute32, signed absolute32, STATE bytes, original unwind
        /// references (linked unwind rewriting is not claimed).
        pub fn runtime_correspondence_counts(&self) -> (usize, usize, usize, usize, u64, usize) {
            let r = self.runtime;
            (
                r.functions,
                r.relative,
                r.absolute,
                r.signed_absolute,
                r.state_bytes,
                r.unwind_relocations,
            )
        }
        pub fn check_binding(
            &self,
            proof: &VerifiedStreamLoop,
            policy: &OwnO0ScalarStreamPolicy,
        ) -> Result<(), OwnO0Error> {
            if !std::ptr::eq(self.proof, proof) || &self.policy != policy {
                return Err(OwnO0Error::BindingRejected(
                    "original scalar stream proof or finite policy differs".into(),
                ));
            }
            Ok(())
        }
    }

    impl<'proof> OwnO0ScalarStreamModelReport<'proof> {
        fn sealed_copy(&self) -> Self {
            Self {
                proof: self.proof,
                policy: self.policy.clone(),
                source: self.source.clone(),
                cutpoints: self.cutpoints,
                runtime: self.runtime,
            }
        }

        fn same_evidence(&self, original: &Self) -> bool {
            std::ptr::eq(self.proof, original.proof)
                && self.policy == original.policy
                && self.source == original.source
                && self.cutpoints == original.cutpoints
                && self.runtime == original.runtime
        }
    }

    fn bounded_policy(proof: &VerifiedStreamLoop, policy: &OwnO0ScalarStreamPolicy) -> bool {
        let n = proof.plan().limit;
        n <= rable_mir::stream_loop::MAX_READS && policy.reads.len() as u64 <= n + 2
    }

    fn prepare_source(
        proof: &VerifiedStreamLoop,
        policy: &OwnO0ScalarStreamPolicy,
    ) -> Result<(ReserveOutcome, source::Report, History), OwnO0Error> {
        let reserve = match policy.reserve {
            OwnO0ScalarStreamReserve::Available => ReserveOutcome::Available,
            OwnO0ScalarStreamReserve::Denied => ReserveOutcome::Denied,
        };
        let mut expected = vec![];
        let report = source::observe_checked_stream(
            proof.plan(),
            source::Schedule {
                reserve,
                reads: &policy.reads,
                release: ReleaseOutcome::Released,
            },
            65_536,
            &mut |event, prefix| expected.push((event, prefix.cloned())),
        )
        .map_err(|why| {
            OwnO0Error::ModelRejected(format!("original stream source rejection: {why:?}"))
        })?;
        if !matches!(
            report.completion,
            source::Completion::Returned(_)
                | source::Completion::Incomplete(source::Incomplete::MissingReadResponse)
        ) {
            return Err(OwnO0Error::ModelRejected(
                "original stream source stopped outside modeled outcomes".into(),
            ));
        }
        Ok((reserve, report, expected))
    }

    struct CheckedScalarStream<'proof> {
        report: OwnO0ScalarStreamModelReport<'proof>,
        buffer: Vec<u8>,
        io: Vec<u8>,
        held: Retained,
    }

    // One unchanged finite model gate for both report-only and linked-data
    // routes. No caller path, runtime selection, fallback or generated launch.
    fn checked_model_candidate<'proof>(
        proof: &'proof VerifiedStreamLoop,
        policy: OwnO0ScalarStreamPolicy,
    ) -> Result<CheckedScalarStream<'proof>, OwnO0Error> {
        let n = proof.plan().limit;
        if !bounded_policy(proof, &policy) {
            return Err(OwnO0Error::RouteRejected(
                "canonical scalar stream finite policy exceeds original bound".into(),
            ));
        }
        let c = Candidate::build(proof).map_err(OwnO0Error::RouteRejected)?;
        let probes = probes(&c).map_err(OwnO0Error::RouteRejected)?;
        let (reserve, report, expected) = prepare_source(proof, &policy)?;
        let buffer = crate::buffer_link::compile_buffer_runtime(false, false)
            .map_err(OwnO0Error::ModelRejected)?;
        let io = crate::io_link::compile_runtime().map_err(OwnO0Error::ModelRejected)?;
        let retained = Retained::link(&c, &buffer, &io).map_err(OwnO0Error::ModelRejected)?;
        retained.check().map_err(OwnO0Error::ModelRejected)?;
        // Exactly the same buffer object compiled and linked on this
        // scalar route, with identical embedded source/config to Vector.
        // The extra fixed byte-IO body is bound independently as well.
        bind_startup(&retained.bytes).map_err(OwnO0Error::BindingRejected)?;
        let runtime = bind_scalar_stream_runtime(&buffer, &io, &retained.bytes)
            .map_err(OwnO0Error::BindingRejected)?;
        let missing = missing_error(&retained.bytes).map_err(OwnO0Error::ModelRejected)?;
        let reads: Vec<_> = policy.reads.iter().copied().map(stdin).collect();
        let (actual, snapshots) = stream_machine::canonical_scalar(
            &retained.bytes,
            FUEL,
            StreamPolicy {
                reads: &reads,
                max_reads: n,
                allow_mmap_at_most: if reserve == ReserveOutcome::Available {
                    n
                } else {
                    0
                },
            },
            &probes,
        )
        .map_err(OwnO0Error::ModelRejected)?;
        compare_report(&report, &actual, &missing).map_err(OwnO0Error::ModelRejected)?;
        compare_owner(n, &expected, &snapshots).map_err(OwnO0Error::ModelRejected)?;
        retained.check().map_err(OwnO0Error::ModelRejected)?;
        c.bind_linked_image(&retained.bytes)
            .map_err(OwnO0Error::BindingRejected)?;
        bind_startup(&retained.bytes).map_err(OwnO0Error::BindingRejected)?;
        if bind_scalar_stream_runtime(&buffer, &io, &retained.bytes)
            .map_err(OwnO0Error::BindingRejected)?
            != runtime
        {
            return Err(OwnO0Error::BindingRejected(
                "original scalar stream runtime correspondence changed".into(),
            ));
        }
        let answer = OwnO0ScalarStreamModelReport {
            proof,
            policy,
            source: report,
            cutpoints: snapshots.len(),
            runtime,
        };
        answer.check_binding(proof, &answer.policy)?;
        Ok(CheckedScalarStream {
            report: answer,
            buffer,
            io,
            held: retained,
        })
    }

    /// Validate one original canonical stream proof (N<=64) with a finite
    /// explicit response prefix. Requires the existing compiler-owned
    /// rustc/as/ld tooling and private temporary link storage. The resulting
    /// image is decoded only; no generated process, caller-selected files,
    /// alternate producer, or output publication is involved. The report
    /// alone retains no linked bytes.
    pub fn validate_experimental_own_scalar_stream<'proof>(
        proof: &'proof VerifiedStreamLoop,
        policy: OwnO0ScalarStreamPolicy,
    ) -> Result<OwnO0ScalarStreamModelReport<'proof>, OwnO0Error> {
        Ok(checked_model_candidate(proof, policy)?.report)
    }

    /// Immutable linked model data for one original sealed proof and the
    /// exact finite policy. Incomplete missing reads remain incomplete:
    /// the attached report includes the prefix/live-owner evidence, not a
    /// completed execution. This is not a native-ready or artifact-admission
    /// token. No path, generated process, publication or fallback method.
    pub struct OwnO0ScalarStreamLinkedArtifact<'proof> {
        proof: &'proof VerifiedStreamLoop,
        policy: OwnO0ScalarStreamPolicy,
        buffer: Box<[u8]>,
        original_buffer: Box<[u8]>,
        io: Box<[u8]>,
        original_io: Box<[u8]>,
        bytes: Box<[u8]>,
        readback: Box<[u8]>,
        report: OwnO0ScalarStreamModelReport<'proof>,
        report_seal: OwnO0ScalarStreamModelReport<'proof>,
    }

    impl std::fmt::Debug for OwnO0ScalarStreamLinkedArtifact<'_> {
        fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            out.debug_struct("OwnO0ScalarStreamLinkedArtifact")
                .field("byte_len", &self.bytes.len())
                .field("report", &self.report)
                .finish_non_exhaustive()
        }
    }

    impl OwnO0ScalarStreamLinkedArtifact<'_> {
        /// Whole immutable linker image as data, not an execution token.
        pub fn bytes(&self) -> &[u8] {
            &self.bytes
        }

        pub fn report(&self) -> &OwnO0ScalarStreamModelReport<'_> {
            &self.report
        }

        /// Re-derive the exact private caller from the original proof and
        /// check the startup, actual linked call targets, fixed buffer/IO
        /// bytes and loader-visible STATE. No second linker image or machine
        /// invocation. Compare sealed full report and independent whole
        /// readback; additionally rederive source report/cutpoint inventory
        /// from the same bounded policy, including typed pending evidence.
        pub fn check_binding(
            &self,
            proof: &VerifiedStreamLoop,
            policy: &OwnO0ScalarStreamPolicy,
        ) -> Result<(), OwnO0Error> {
            self.report.check_binding(proof, policy)?;
            let check = || -> R<()> {
                if !std::ptr::eq(self.proof, proof)
                    || &self.policy != policy
                    || !bounded_policy(proof, policy)
                    || self.bytes.is_empty()
                    || self.bytes != self.readback
                    || self.buffer != self.original_buffer
                    || self.io != self.original_io
                    || !self.report.same_evidence(&self.report_seal)
                {
                    return Err(err(
                        "retained original scalar stream proof, policy, whole image/runtime or report differs",
                    ));
                }
                let (_, source, expected) = prepare_source(proof, policy)
                    .map_err(|why| err(&format!("source replay rejected: {why:?}")))?;
                if source != self.report.source || expected.len() != self.report.cutpoints {
                    return Err(err(
                        "retained scalar stream source report/cutpoint inventory differs",
                    ));
                }
                let candidate = Candidate::build(proof)?;
                candidate.validate_fixed_runtime(&self.buffer, &self.io)?;
                candidate.bind_linked_image(&self.bytes)?;
                bind_startup(&self.bytes)?;
                if bind_scalar_stream_runtime(&self.buffer, &self.io, &self.bytes)?
                    != self.report.runtime
                {
                    return Err(err("retained scalar stream runtime differs from report"));
                }
                Ok(())
            };
            check().map_err(OwnO0Error::BindingRejected)
        }
    }

    /// Return the exact immutable linked data already accepted by the same
    /// bounded source/decoded model gate as the report API. Independent whole
    /// readback and checked private-storage cleanup precede return. This
    /// supplies only model evidence for the selected policy, not admission
    /// or permission for an arbitrary policy or native launch.
    pub fn compile_experimental_own_scalar_stream_linked<'proof>(
        proof: &'proof VerifiedStreamLoop,
        policy: OwnO0ScalarStreamPolicy,
    ) -> Result<OwnO0ScalarStreamLinkedArtifact<'proof>, OwnO0Error> {
        let CheckedScalarStream {
            report,
            buffer,
            io,
            held,
        } = checked_model_candidate(proof, policy)?;
        let ClosedReadback { bytes, readback } = held
            .readback_and_close()
            .map_err(OwnO0Error::BindingRejected)?;
        let buffer = buffer.into_boxed_slice();
        let io = io.into_boxed_slice();
        let artifact = OwnO0ScalarStreamLinkedArtifact {
            proof,
            policy: report.policy.clone(),
            original_buffer: buffer.clone(),
            buffer,
            original_io: io.clone(),
            io,
            bytes,
            readback,
            report_seal: report.sealed_copy(),
            report,
        };
        artifact.check_binding(proof, artifact.report.policy())?;
        Ok(artifact)
    }

    /// Distinct ordered phases of the original scalar Validate corpus, plus
    /// explicit supplemental missing-read policies. Repeated equal schedules
    /// are retained (including the original final initial-error repeat).
    #[derive(Clone, Copy, Debug, Eq, PartialEq)]
    pub enum OwnO0ScalarStreamCoveragePhase {
        LegacyEof { length: u64 },
        LegacyError { length: u64 },
        LegacyInitialError,
        MissingPrefix { length: u64 },
    }

    #[derive(Clone, Debug, Eq, PartialEq)]
    pub struct OwnO0ScalarStreamCoverageRow {
        ordinal: usize,
        phase: OwnO0ScalarStreamCoveragePhase,
        policy: OwnO0ScalarStreamPolicy,
        source: source::Report,
        actual: Result<ElfStreamObservation, String>,
        // Exact actual caller/frame/owner cutpoints, including the observed
        // pending syscall point, never a synthesized partial success.
        snapshots: Vec<Snapshot>,
    }
    impl OwnO0ScalarStreamCoverageRow {
        pub fn ordinal(&self) -> usize {
            self.ordinal
        }
        pub fn phase(&self) -> OwnO0ScalarStreamCoveragePhase {
            self.phase
        }
        pub fn policy(&self) -> &OwnO0ScalarStreamPolicy {
            &self.policy
        }
        pub fn source_report(&self) -> &source::Report {
            &self.source
        }
        pub fn compared_cutpoints(&self) -> usize {
            self.snapshots.len()
        }
        /// No returned decoded observation is supplied on a missing read.
        pub fn completed_observation(&self) -> Option<&ElfStreamObservation> {
            self.actual.as_ref().ok()
        }
        pub fn missing_read_diagnostic(&self) -> Option<&str> {
            self.actual.as_ref().err().map(String::as_str)
        }
    }

    #[derive(Clone, Debug, Eq, PartialEq)]
    struct CoverageEvidence {
        rows: Vec<OwnO0ScalarStreamCoverageRow>,
        // Typed ReadOutcome has no malformed scalar byte variant. Preserve
        // actual overlong policy rejection, NOT a fabricated source fault or
        // partially decoded result. These policies never enter execution.
        rejected_policies: Vec<(OwnO0ScalarStreamPolicy, String)>,
        runtime: RuntimeCorrespondence,
        completed_instructions: u64,
    }

    /// All original finite Validate schedules and supplemental exact missing
    /// boundaries on one already accepted immutable scalar stream image.
    /// A report can never confer native, publication, arbitrary-policy or
    /// execution authority. No caller path/runtime/sequence is accepted.
    pub struct OwnO0ScalarStreamCoverageReport<'artifact, 'proof> {
        artifact: &'artifact OwnO0ScalarStreamLinkedArtifact<'proof>,
        evidence: CoverageEvidence,
        seal: Box<CoverageEvidence>,
    }
    impl std::fmt::Debug for OwnO0ScalarStreamCoverageReport<'_, '_> {
        fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            out.debug_struct("OwnO0ScalarStreamCoverageReport")
                .field("completed", &self.completed_cases())
                .field("missing", &self.missing_cases())
                .field("rejected_policies", &self.evidence.rejected_policies.len())
                .finish_non_exhaustive()
        }
    }
    impl OwnO0ScalarStreamCoverageReport<'_, '_> {
        pub fn rows(&self) -> &[OwnO0ScalarStreamCoverageRow] {
            &self.evidence.rows
        }
        pub fn completed_cases(&self) -> usize {
            self.evidence
                .rows
                .iter()
                .filter(|row| row.actual.is_ok())
                .count()
        }
        pub fn missing_cases(&self) -> usize {
            self.evidence.rows.len() - self.completed_cases()
        }
        /// Count decoded work only where the actual decoder returned a
        /// complete observation; no synthetic instruction counts on errors.
        pub fn completed_decoded_instructions(&self) -> u64 {
            self.evidence.completed_instructions
        }
        pub fn rejected_policies(&self) -> &[(OwnO0ScalarStreamPolicy, String)] {
            &self.evidence.rejected_policies
        }
        /// Original immutable artifact identity, exact complete inventory and
        /// independent same-bytes source/actual replay. No linker invocation.
        pub fn check_binding(
            &self,
            artifact: &OwnO0ScalarStreamLinkedArtifact<'_>,
            proof: &VerifiedStreamLoop,
        ) -> Result<(), OwnO0Error> {
            if !std::ptr::eq(self.artifact, artifact)
                || !std::ptr::eq(artifact.proof, proof)
                || self.evidence != *self.seal
            {
                return Err(OwnO0Error::BindingRejected(err(
                    "scalar coverage original artifact, proof or exact report seal differs",
                )));
            }
            let replay = collect_coverage(artifact, proof)?;
            if replay != self.evidence {
                return Err(OwnO0Error::BindingRejected(err(
                    "scalar coverage same-image ordered replay differs",
                )));
            }
            Ok(())
        }
    }

    fn original_validate_policies(
        n: u64,
    ) -> R<Vec<(OwnO0ScalarStreamCoveragePhase, OwnO0ScalarStreamPolicy)>> {
        use OwnO0ScalarStreamCoveragePhase as Phase;
        use OwnO0ScalarStreamReserve::{Available, Denied};
        use ReadOutcome::{Byte, Eof, Error};
        if n > rable_mir::stream_loop::MAX_READS {
            return Err(err("original scalar Validate bound differs"));
        }
        let mut rows = Vec::new();
        // Exactly the previous CLI Validate's length/content/EOF/error order.
        // Its allocation limits 0 and 1MiB represent these exact two reserve
        // outcomes for this single proved N<=64 allocation, not new runtime
        // limits. The existing canonical decoder retains its 0/N limits.
        for length in 0..=n + 1 {
            let bytes = (0..length)
                .map(|i| Byte(((i * 73 + length * 17) & 255) as u8))
                .collect::<Vec<_>>();
            for (phase, terminal) in [
                (Phase::LegacyEof { length }, Eof),
                (Phase::LegacyError { length }, Error),
            ] {
                for reserve in [Denied, Available] {
                    let mut reads = bytes.clone();
                    reads.push(terminal);
                    rows.push((phase, OwnO0ScalarStreamPolicy { reserve, reads }));
                }
            }
        }
        // Explicit wrong-direction input's original abstract Error comparison,
        // including both ordinary reservation outcomes and duplicate schedule.
        for reserve in [Denied, Available] {
            rows.push((
                Phase::LegacyInitialError,
                OwnO0ScalarStreamPolicy {
                    reserve,
                    reads: vec![Error],
                },
            ));
        }
        // Separate missing-response boundary at every reachable successful
        // read prefix, not part of legacy completed Validate count.
        for length in 0..n {
            let reads = (0..length)
                .map(|i| Byte(((i * 73 + length * 17) & 255) as u8))
                .collect();
            rows.push((
                Phase::MissingPrefix { length },
                OwnO0ScalarStreamPolicy {
                    reserve: Available,
                    reads,
                },
            ));
        }
        if rows.len() as u64 != 4 * (n + 2) + 2 + n || rows.len() > 330 {
            return Err(err("exact original scalar policy inventory differs"));
        }
        Ok(rows)
    }

    fn collect_coverage(
        artifact: &OwnO0ScalarStreamLinkedArtifact<'_>,
        proof: &VerifiedStreamLoop,
    ) -> Result<CoverageEvidence, OwnO0Error> {
        artifact.check_binding(proof, &artifact.policy)?;
        let n = proof.plan().limit;
        let rows = original_validate_policies(n).map_err(OwnO0Error::RouteRejected)?;
        let c = Candidate::build(proof).map_err(OwnO0Error::RouteRejected)?;
        let probes = probes(&c).map_err(OwnO0Error::RouteRejected)?;
        c.validate_fixed_runtime(&artifact.buffer, &artifact.io)
            .map_err(OwnO0Error::BindingRejected)?;
        let runtime = bind_scalar_stream_runtime(&artifact.buffer, &artifact.io, &artifact.bytes)
            .map_err(OwnO0Error::BindingRejected)?;
        if runtime != artifact.report.runtime {
            return Err(OwnO0Error::BindingRejected(err(
                "scalar coverage runtime differs from original artifact",
            )));
        }
        let missing = missing_error(&artifact.bytes).map_err(OwnO0Error::BindingRejected)?;
        let mut evidence = CoverageEvidence {
            rows: Vec::new(),
            rejected_policies: Vec::new(),
            runtime,
            completed_instructions: 0,
        };
        for (ordinal, (phase, policy)) in rows.into_iter().enumerate() {
            if !bounded_policy(proof, &policy) {
                return Err(OwnO0Error::RouteRejected(err(
                    "generated scalar policy outside exact original bound",
                )));
            }
            let (reserve, source_report, expected) = prepare_source(proof, &policy)?;
            // Legacy Validate's independent source interpreter/fuel remains
            // authoritative. The source cutpoint observer must agree exactly.
            let old = source::run_checked_stream(
                proof.plan(),
                source::Schedule {
                    reserve,
                    reads: &policy.reads,
                    release: ReleaseOutcome::Released,
                },
                20_000,
            )
            .map_err(|why| {
                OwnO0Error::ModelRejected(err(&format!(
                    "original Validate reference rejected: {why:?}"
                )))
            })?;
            if old != source_report {
                return Err(OwnO0Error::ModelRejected(err(
                    "original Validate source report differs from watched source",
                )));
            }
            let reads = policy.reads.iter().copied().map(stdin).collect::<Vec<_>>();
            let (actual, snapshots) = stream_machine::canonical_scalar(
                &artifact.bytes,
                FUEL,
                StreamPolicy {
                    reads: &reads,
                    max_reads: n,
                    allow_mmap_at_most: if reserve == ReserveOutcome::Available {
                        n
                    } else {
                        0
                    },
                },
                &probes,
            )
            .map_err(OwnO0Error::ModelRejected)?;
            compare_report(&source_report, &actual, &missing).map_err(OwnO0Error::ModelRejected)?;
            compare_owner(n, &expected, &snapshots).map_err(OwnO0Error::ModelRejected)?;
            match (phase, &source_report.completion, &actual) {
                (
                    OwnO0ScalarStreamCoveragePhase::MissingPrefix { length },
                    Completion::Incomplete(Incomplete::MissingReadResponse),
                    Err(why),
                ) if why == &missing
                    && source_report.owner_live
                    && source_report.returned_length().is_none()
                    && source_report.reads.len() as u64 == length
                    && snapshots.last().is_some_and(|s| s.point == P::PendingRead) => {}
                (phase, Completion::Returned(_), Ok(observed))
                    if !matches!(phase, OwnO0ScalarStreamCoveragePhase::MissingPrefix { .. })
                        && !source_report.owner_live
                        && observed.elf.instructions > 0
                        && observed.elf.instructions <= FUEL =>
                {
                    let projected: Vec<_> = source_report
                        .reads
                        .iter()
                        .filter_map(|r| match r.response {
                            ReadOutcome::Byte(byte) => Some(byte),
                            _ => None,
                        })
                        .collect();
                    if source_report.returned_length() != Some(projected.len() as u64)
                        || source_report.prefix.as_ref().map(|p| p.bytes.as_slice())
                            != Some(projected.as_slice())
                    {
                        return Err(OwnO0Error::ModelRejected(err(
                            "original Validate completed prefix/return relation differs",
                        )));
                    }
                    evidence.completed_instructions = evidence
                        .completed_instructions
                        .checked_add(observed.elf.instructions)
                        .ok_or_else(|| {
                            OwnO0Error::ModelRejected(err(
                                "scalar coverage decoded instruction sum overflow",
                            ))
                        })?;
                }
                _ => {
                    return Err(OwnO0Error::ModelRejected(err(
                        "scalar coverage original completed/pending policy class differs",
                    )));
                }
            }
            evidence.rows.push(OwnO0ScalarStreamCoverageRow {
                ordinal,
                phase,
                policy,
                source: source_report,
                actual,
                snapshots,
            });
        }
        // No scalar malformed-byte representation exists. An overlong typed
        // policy (N+3) is the independent negative policy boundary, rejected
        // before any machine snapshot or source report is manufactured.
        for reserve in [
            OwnO0ScalarStreamReserve::Denied,
            OwnO0ScalarStreamReserve::Available,
        ] {
            let policy = OwnO0ScalarStreamPolicy {
                reserve,
                reads: vec![ReadOutcome::Eof; (n + 3) as usize],
            };
            if bounded_policy(proof, &policy) {
                return Err(OwnO0Error::ModelRejected(err(
                    "overlong scalar policy unexpectedly admitted",
                )));
            }
            let reads = policy.reads.iter().copied().map(stdin).collect::<Vec<_>>();
            let diagnostic = stream_machine::canonical_scalar(
                &artifact.bytes,
                FUEL,
                StreamPolicy {
                    reads: &reads,
                    max_reads: n,
                    allow_mmap_at_most: if reserve == OwnO0ScalarStreamReserve::Available {
                        n
                    } else {
                        0
                    },
                },
                &probes,
            )
            .err()
            .ok_or_else(|| {
                OwnO0Error::ModelRejected(err("overlong scalar policy unexpectedly decoded"))
            })?;
            if diagnostic != "canonical scalar stream policy outside original bound" {
                return Err(OwnO0Error::ModelRejected(err(
                    "overlong scalar policy rejection differs",
                )));
            }
            evidence.rejected_policies.push((policy, diagnostic));
        }
        let completed = evidence.rows.iter().filter(|r| r.actual.is_ok()).count() as u64;
        let incomplete = evidence.rows.len() as u64 - completed;
        if (completed, incomplete, evidence.rejected_policies.len()) != (4 * (n + 2) + 2, n, 2) {
            return Err(OwnO0Error::ModelRejected(err(
                "scalar original policy/supplemental boundary inventory differs",
            )));
        }
        // Independently bind original caller, runtime/startup and immutable
        // whole-image/readback both before and after all model observations.
        artifact.check_binding(proof, &artifact.policy)?;
        Ok(evidence)
    }

    impl<'proof> OwnO0ScalarStreamLinkedArtifact<'proof> {
        /// Model-only full original Validate schedule coverage on the very
        /// same immutable image, followed by independent same-image replay.
        /// No new linker/build route or native validation marker.
        pub fn validate_original_policy_corpus(
            &self,
            proof: &VerifiedStreamLoop,
        ) -> Result<OwnO0ScalarStreamCoverageReport<'_, 'proof>, OwnO0Error> {
            let evidence = collect_coverage(self, proof)?;
            let report = OwnO0ScalarStreamCoverageReport {
                artifact: self,
                seal: Box::new(evidence.clone()),
                evidence,
            };
            report.check_binding(self, proof)?;
            Ok(report)
        }
    }

    #[test]
    fn exact_scalar_original_validate_coverage_rejects_paired_policy_and_actual_mutations_no_launch()
     {
        let plan = rable_mir::stream_loop::StreamLoopPlan::canonical(2).unwrap();
        let proof = rable_logic::verify_bounded_stream(&plan).unwrap();
        let original = OwnO0ScalarStreamPolicy {
            reserve: OwnO0ScalarStreamReserve::Available,
            reads: vec![ReadOutcome::Eof],
        };
        let artifact =
            compile_experimental_own_scalar_stream_linked(&proof, original.clone()).unwrap();
        let separate = compile_experimental_own_scalar_stream_linked(&proof, original).unwrap();
        assert_eq!(artifact.bytes(), separate.bytes());
        let mut report = artifact.validate_original_policy_corpus(&proof).unwrap();
        assert_eq!(
            (
                report.completed_cases(),
                report.missing_cases(),
                report.rejected_policies().len()
            ),
            (18, 2, 2)
        );
        assert!(report.check_binding(&separate, &proof).is_err());
        assert!(report.check_binding(&artifact, &proof.clone()).is_err());
        let good = report.evidence.clone();
        // The last legacy Error pair duplicates the first zero-length Error
        // pair exactly, but the original ordered phase remains significant.
        assert_eq!(good.rows[2].policy, good.rows[16].policy);
        assert_ne!(good.rows[2].phase, good.rows[16].phase);
        report.evidence.rows[16].phase = good.rows[2].phase;
        assert!(report.check_binding(&artifact, &proof).is_err());
        *report.seal = report.evidence.clone();
        assert!(report.check_binding(&artifact, &proof).is_err());
        report.evidence = good.clone();
        // Complete same-status actual evidence, pending read snapshot, and
        // malformed policy diagnostics remain independently replay-bound.
        report.evidence.rows[1]
            .actual
            .as_mut()
            .unwrap()
            .elf
            .instructions ^= 1;
        *report.seal = report.evidence.clone();
        assert!(report.check_binding(&artifact, &proof).is_err());
        report.evidence = good.clone();
        report.evidence.rows[19]
            .snapshots
            .last_mut()
            .unwrap()
            .completed += 1;
        *report.seal = report.evidence.clone();
        assert!(report.check_binding(&artifact, &proof).is_err());
        report.evidence = good.clone();
        report.evidence.rows[19].actual = Err("synthetic EOF".to_owned());
        *report.seal = report.evidence.clone();
        assert!(report.check_binding(&artifact, &proof).is_err());
        report.evidence = good.clone();
        report.evidence.rejected_policies[0].1.push_str(" changed");
        *report.seal = report.evidence.clone();
        assert!(report.check_binding(&artifact, &proof).is_err());
        report.evidence = good.clone();
        report.evidence.rows[1].ordinal ^= 1;
        *report.seal = report.evidence.clone();
        assert!(report.check_binding(&artifact, &proof).is_err());
        report.evidence = good.clone();
        *report.seal = good;
        report.check_binding(&artifact, &proof).unwrap();
    }

    #[test]
    fn exact_scalar_plain_buffer_and_byte_io_runtime_correspondence_no_launch() {
        use object_reader::{
            Object, ObjectSection, ObjectSymbol, RelocationFlags, read::elf::ElfFile64,
        };
        // Compile the actual same original configuration invoked by the
        // accepted Vector route; check full ET_REL byte identity, not merely
        // its relocation counts or exported names.
        let buffer = crate::buffer_link::compile_buffer_runtime(false, false).unwrap();
        let vector_config = crate::buffer_link::compile_buffer_runtime(false, false).unwrap();
        assert_eq!(buffer, vector_config);
        let io = crate::io_link::compile_runtime().unwrap();
        let plan = rable_mir::stream_loop::StreamLoopPlan::canonical(2).unwrap();
        let proof = rable_logic::verify_bounded_stream(&plan).unwrap();
        let c = Candidate::build(&proof).unwrap();
        let retained = Retained::link(&c, &buffer, &io).unwrap();
        let bind = |bytes: &[u8]| bind_scalar_stream_runtime(&buffer, &io, bytes);
        bind_startup(&retained.bytes).unwrap();
        let facts = bind(&retained.bytes).unwrap();
        assert_eq!(
            facts,
            RuntimeCorrespondence {
                functions: 10,
                relative: 131,
                absolute: 16,
                signed_absolute: 18,
                state_bytes: 520,
                unwind_relocations: 10,
            }
        );

        let image = ElfFile64::<object_reader::Endianness>::parse(&*retained.bytes).unwrap();
        let symbol = |name: &str| {
            let s = image.symbols().find(|s| s.name() == Ok(name)).unwrap();
            let sec = image.section_by_index(s.section_index().unwrap()).unwrap();
            usize::try_from(sec.file_range().unwrap().0 + s.address() - sec.address()).unwrap()
        };
        let obj = ElfFile64::<object_reader::Endianness>::parse(&*buffer).unwrap();
        let state = obj
            .symbols()
            .find(|s| s.name().is_ok_and(|n| n.ends_with("STATE")))
            .unwrap();
        let state_at = symbol(state.name().unwrap());
        for where_in_image in [
            state_at + 512,
            symbol("rable_io_read_byte"),
            symbol("rable_io_write_byte"),
            symbol("rable_buffer_write"),
        ] {
            let mut changed = retained.bytes.clone();
            changed[where_in_image] ^= 1;
            assert!(bind(&changed).is_err());
        }
        // Every admitted STATE relocation equation is exercised by changing
        // one actual linked field while retaining caller bindings.
        for kind in [2, 10, 11] {
            let (name, offset) = crate::buffer_link::FUNCTIONS
                .iter()
                .find_map(|(name, _)| {
                    let sec = obj.section_by_name(&format!(".text.{name}")).unwrap();
                    sec.relocations()
                        .find(|(_, r)| r.flags() == (RelocationFlags::Elf { r_type: kind }))
                        .map(|(off, _)| (*name, usize::try_from(off).unwrap()))
                })
                .unwrap();
            let mut changed = retained.bytes.clone();
            changed[symbol(name) + offset] ^= 1;
            assert!(bind(&changed).is_err());
        }
        let mut changed = retained.bytes.clone();
        changed[symbol("_start") + 1] ^= 1;
        assert!(bind_startup(&changed).is_err());
        let mut changed = retained.bytes.clone();
        changed[symbol("rable_main")] ^= 1;
        assert!(c.bind_linked_image(&changed).is_err());

        // Independent loader-visible correspondence, not section metadata alone.
        let phoff = u64::from_le_bytes(retained.bytes[32..40].try_into().unwrap()) as usize;
        let phnum = u16::from_le_bytes(retained.bytes[56..58].try_into().unwrap()) as usize;
        let writable = (0..phnum)
            .map(|i| phoff + i * 56)
            .find(|&at| retained.bytes[at..at + 8] == [1, 0, 0, 0, 6, 0, 0, 0])
            .unwrap();
        let mut changed = retained.bytes.clone();
        changed[writable + 4] = 7;
        assert!(bind(&changed).is_err());
        let mut changed = retained.bytes.clone();
        let memsz = u64::from_le_bytes(changed[writable + 40..writable + 48].try_into().unwrap());
        changed[writable + 40..writable + 48].copy_from_slice(&(memsz + 8).to_le_bytes());
        assert!(bind(&changed).is_err());

        // On the independent original I/O object the only two actual
        // relocation records are PC32 unwind references, not masked text.
        let original_io = ElfFile64::<object_reader::Endianness>::parse(&*io).unwrap();
        let rela_at = original_io
            .section_by_name(".rela.eh_frame")
            .unwrap()
            .file_range()
            .unwrap()
            .0 as usize;
        let mut changed = io.clone();
        changed[rela_at + 8..rela_at + 12].copy_from_slice(&10u32.to_le_bytes());
        assert!(bind_scalar_stream_runtime(&buffer, &changed, &retained.bytes).is_err());
        let mut changed = io.clone();
        changed[rela_at + 16] ^= 1;
        assert!(bind_scalar_stream_runtime(&buffer, &changed, &retained.bytes).is_err());
        let mut changed = io.clone();
        let text_at = original_io
            .section_by_name(".text.rable_io_write_byte")
            .unwrap()
            .file_range()
            .unwrap()
            .0 as usize;
        changed[text_at] ^= 1;
        assert!(bind_scalar_stream_runtime(&buffer, &changed, &retained.bytes).is_err());
        // Different runtime configuration is not made equivalent by a
        // coincidentally matching or unused result.
        let file_runtime =
            crate::buffer_link::compile_buffer_runtime_config(false, false, true, false).unwrap();
        assert!(bind_scalar_stream_runtime(&file_runtime, &io, &retained.bytes).is_err());
        retained.check().unwrap();
    }

    #[test]
    fn exact_scalar_stream_linked_artifact_rejects_detached_and_changed_evidence_no_launch() {
        use object_reader::{Object, ObjectSection, ObjectSymbol, read::elf::ElfFile64};
        use source::{Completion, Exit, Incomplete, ReadOutcome};
        let plan = rable_mir::stream_loop::StreamLoopPlan::canonical(13).unwrap();
        let proof = rable_logic::verify_bounded_stream(&plan).unwrap();
        let policy = OwnO0ScalarStreamPolicy {
            reserve: OwnO0ScalarStreamReserve::Available,
            reads: vec![ReadOutcome::Byte(0), ReadOutcome::Byte(255)],
        };
        let mut a = compile_experimental_own_scalar_stream_linked(&proof, policy.clone()).unwrap();
        assert_eq!(
            a.report.source.completion,
            Completion::Incomplete(Incomplete::MissingReadResponse)
        );
        assert!(a.report.source.owner_live);
        assert!(a.report.source.returned_length().is_none());
        assert!(a.check_binding(&proof, &policy).is_ok());
        assert!(a.check_binding(&proof.clone(), &policy).is_err());
        let mut wrong_policy = policy.clone();
        wrong_policy.reads.push(ReadOutcome::Eof);
        assert!(a.check_binding(&proof, &wrong_policy).is_err());

        let offset = |raw: &[u8], name: &str| {
            let file = ElfFile64::<object_reader::Endianness>::parse(raw).unwrap();
            let sym = file.symbols().find(|s| s.name() == Ok(name)).unwrap();
            let sec = file.section_by_index(sym.section_index().unwrap()).unwrap();
            usize::try_from(sec.file_range().unwrap().0 + sym.address() - sec.address()).unwrap()
        };
        let state_name = {
            let file = ElfFile64::<object_reader::Endianness>::parse(&*a.buffer).unwrap();
            file.symbols()
                .find(|s| s.name().is_ok_and(|n| n.ends_with("STATE")))
                .unwrap()
                .name()
                .unwrap()
                .to_owned()
        };
        a.bytes[0] ^= 1;
        assert!(a.check_binding(&proof, &policy).is_err());
        a.bytes[0] ^= 1;

        // Both compiler-owned original object identities, not only their
        // exported names or eventual machine result.
        let at = offset(&a.buffer, "rable_buffer_write");
        a.buffer[at] ^= 1;
        assert!(a.check_binding(&proof, &policy).is_err());
        a.original_buffer[at] ^= 1;
        assert!(a.check_binding(&proof, &policy).is_err());
        a.buffer[at] ^= 1;
        a.original_buffer[at] ^= 1;
        let at = offset(&a.io, "rable_io_write_byte");
        a.io[at] ^= 1;
        assert!(a.check_binding(&proof, &policy).is_err());
        a.original_io[at] ^= 1;
        assert!(a.check_binding(&proof, &policy).is_err());
        a.io[at] ^= 1;
        a.original_io[at] ^= 1;

        // Even both image copies agreeing cannot bypass independent caller
        // call-target, startup, byte-I/O, and loaded STATE correspondence.
        let candidate = Candidate::build(&proof).unwrap();
        let call = candidate.emission().body.calls[0].opcode + 1;
        for at in [
            offset(a.bytes(), "rable_main") + call,
            offset(a.bytes(), "_start") + 1,
            offset(a.bytes(), "rable_io_read_byte"),
            offset(a.bytes(), "rable_io_write_byte"),
            offset(a.bytes(), "rable_buffer_write"),
            offset(a.bytes(), &state_name) + 512,
        ] {
            a.bytes[at] ^= 1;
            a.readback[at] ^= 1;
            assert!(a.check_binding(&proof, &policy).is_err());
            a.bytes[at] ^= 1;
            a.readback[at] ^= 1;
        }

        // Complete source report and exact cutpoint count, not just
        // eventual result. The source replay also rejects a simultaneous
        // substitution of the report and its private seal.
        a.report.cutpoints += 1;
        assert!(a.check_binding(&proof, &policy).is_err());
        a.report_seal.cutpoints += 1;
        assert!(a.check_binding(&proof, &policy).is_err());
        a.report.cutpoints -= 1;
        a.report_seal.cutpoints -= 1;
        a.report.source.completion = Completion::Returned(Exit::Eof);
        assert!(a.check_binding(&proof, &policy).is_err());
        a.report_seal.source.completion = Completion::Returned(Exit::Eof);
        assert!(a.check_binding(&proof, &policy).is_err());
        a.report.source.completion = Completion::Incomplete(Incomplete::MissingReadResponse);
        a.report_seal.source.completion = Completion::Incomplete(Incomplete::MissingReadResponse);
        a.report.source.prefix.as_mut().unwrap().bytes[0] = 17;
        assert!(a.check_binding(&proof, &policy).is_err());
        a.report.source.prefix.as_mut().unwrap().bytes[0] = 0;
        assert!(a.check_binding(&proof, &policy).is_ok());

        // A terminal response leaves an unused suffix. Corrupt the two
        // report policy copies to the same alternative suffix: the artifact
        // still checks its original independently retained policy.
        let full = OwnO0ScalarStreamPolicy {
            reserve: OwnO0ScalarStreamReserve::Available,
            reads: vec![ReadOutcome::Eof, ReadOutcome::Byte(1)],
        };
        let mut complete =
            compile_experimental_own_scalar_stream_linked(&proof, full.clone()).unwrap();
        let substitute = OwnO0ScalarStreamPolicy {
            reserve: full.reserve,
            reads: vec![ReadOutcome::Eof, ReadOutcome::Byte(2)],
        };
        complete.report.policy = substitute.clone();
        complete.report_seal.policy = substitute.clone();
        assert!(complete.check_binding(&proof, &substitute).is_err());
    }
}
#[cfg(feature = "own-o0-scalar-stream-model")]
pub use normal::*;
