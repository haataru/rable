//! Distinct fixed bulk source/decoded owner correspondence. Check raw
//! destination bytes and untouched suffix, requested and actual counts,
//! exact source rank, token/base continuity, and pending malformed/missing
//! boundaries. No new fixture launch or arbitrary partition claim.
use super::*;
#[cfg(test)]
use rable_semantics::{bulk_stream_reference::BulkResponse, byte_vec::ReleaseOutcome};
use rable_semantics::{
    bulk_stream_reference::{self as source, OwnerBoundary as E, Prefix},
    stream_machine::{self, Point as P, Snapshot},
};

pub(super) fn probes(c: &Candidate<'_>) -> R<Vec<(usize, P)>> {
    let packets = &c.emission().body.packets;
    let packet = |b, i| -> R<_> {
        let mut found = packets
            .iter()
            .filter(|p| p.block == b && p.statement == Some(i));
        let p = found.next().ok_or("bulk source packet absent")?;
        if found.next().is_some() {
            return Err(err("duplicate bulk source packet"));
        }
        Ok(p)
    };
    Ok(vec![
        (packet(0, 0)?.end, P::Empty),
        (packet(0, 1)?.end, P::Reserved),
        (packet(2, 0)?.start, P::Header),
        (packet(3, 1)?.start, P::Request),
        (packet(3, 1)?.end, P::Read),
        (packet(6, 1)?.start, P::BeforeRelease),
        (packet(6, 1)?.end, P::Released),
        (packet(7, 0)?.start, P::BeforeRelease),
        (packet(7, 0)?.end, P::Released),
    ])
}
pub(super) type History = Vec<(E, Option<Prefix>)>;
pub(super) fn compare_owner(n: u64, expected: &History, actual: &[Snapshot]) -> R<()> {
    if actual.len() != expected.len() {
        return Err(err("bulk owner cutpoint count differs"));
    }
    let mut token = None;
    let mut base = None;
    let mut completed = 0;
    let mut total = 0;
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
                if snap.words[2] != n.checked_sub(*rank) || n.checked_sub(*rank) != Some(total) {
                    return Err(err("actual ranked total differs"));
                }
                P::Header
            }
            E::Request { index, requested } => {
                if *index != completed as u64
                    || snap.words[2] != Some(total)
                    || snap.words[4] != Some(*requested)
                    || n.checked_sub(total) != Some(*requested)
                {
                    return Err(err("actual bulk remaining extent differs"));
                }
                P::Request
            }
            E::Missing { index, requested }
            | E::Malformed {
                index, requested, ..
            } => {
                if *index != completed as u64
                    || snap.words[2] != Some(total)
                    || snap.words[4] != Some(*requested)
                {
                    return Err(err(
                        "incomplete bulk read advanced requested extent or total",
                    ));
                }
                P::PendingRead
            }
            E::Read {
                index,
                requested,
                actual,
                response,
            } => {
                let status = match response {
                    ResponseKind::Data => 0,
                    ResponseKind::Eof => 1,
                    ResponseKind::Error => 2,
                };
                if *index != completed as u64
                    || snap.words[2] != Some(total)
                    || snap.words[4] != Some(*requested)
                    || snap.words[3] != Some(*actual)
                    || snap.words[5] != Some(status)
                {
                    return Err(err("actual bulk requested/count/status locals differ"));
                }
                completed += 1;
                total = total.checked_add(*actual).ok_or("bulk total overflow")?;
                P::Read
            }
            E::BeforeRelease(exit) => {
                if *exit != source::Exit::AllocationDenied
                    && (snap.words[7] != Some(total) || snap.words[2] != Some(total))
                {
                    return Err(err("actual bulk final len or accumulated total differs"));
                }
                P::BeforeRelease
            }
            E::Released => P::Released,
        };
        if snap.point != point || snap.completed != completed {
            return Err(err("actual bulk cutpoint/read chronology differs"));
        }
        match (prefix, &snap.mapping, snap.words[0]) {
            (Some(p), Some((address, bytes)), Some(t))
                if p.capacity > 0 && t > 0 && t <= i64::MAX as u64 =>
            {
                if p.bytes.len() as u64 != total
                    || bytes.len() as u64 != p.capacity
                    || bytes.get(..p.bytes.len()) != Some(p.bytes.as_slice())
                    || bytes[p.bytes.len()..].iter().any(|b| *b != 0)
                    || token.is_some_and(|old| old != t)
                    || base.is_some_and(|old| old != *address)
                {
                    return Err(err("actual bulk token/base/mapped prefix/suffix differs"));
                }
                token = Some(t);
                base = Some(*address);
            }
            (Some(p), None, Some(0)) if p.capacity == 0 && p.bytes.is_empty() => (),
            (None, None, Some(0)) if *event == E::Released => (),
            _ => return Err(err("actual live bulk owner/mapping correspondence differs")),
        }
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn actual_own_o0_bulk_stream_owner_cutpoints_fixed_rows() {
    const SOURCE: &str =
        include_str!("../../../rable-mir/tests/fixtures/byte-buffer/bulk-stream-loop.rb");
    let runtime = crate::buffer_link::compile_stream_runtime().unwrap();
    let mut counts = (0, 0, 0);
    let mut mutated = 0;
    for n in [0, 1, 17, 4096] {
        let ast = rable_syntax::parse(&SOURCE.replace("4096", &n.to_string())).unwrap();
        let original = rable_mir::bulk_stream_loop::lower_source(&ast).unwrap();
        let proof = rable_logic::verify_bounded_bulk_stream(&original).unwrap();
        let c = Candidate::build(&proof).unwrap();
        let probes = probes(&c).unwrap();
        let retained = Retained::link(&c, &runtime).unwrap();
        let errors = read_errors(&retained.bytes).unwrap();
        for row in reference_rows(&proof).unwrap() {
            retained.check().unwrap();
            let mut expected = vec![];
            let source_reads: Vec<_> = row
                .replies
                .iter()
                .map(|r| match r {
                    Reply::Data(b) => BulkResponse::Data(b),
                    Reply::Eof => BulkResponse::Eof,
                    Reply::Error => BulkResponse::Error,
                })
                .collect();
            let report = source::observe_checked_bulk_stream(
                proof.plan(),
                source::Schedule {
                    reserve: row.reserve,
                    reads: &source_reads,
                    release: ReleaseOutcome::Released,
                },
                65_536,
                &mut |event, prefix| expected.push((event, prefix.cloned())),
            )
            .unwrap();
            assert_eq!(report, row.report);
            let reads: Vec<_> = row.replies.iter().map(actual_reply).collect();
            let (result, snapshots) = stream_machine::bulk(
                &retained.bytes,
                FUEL,
                BulkStreamPolicy {
                    reads: &reads,
                    max_bytes: n,
                    allow_mmap_at_most: if row.reserve == ReserveOutcome::Available {
                        n
                    } else {
                        0
                    },
                },
                &probes,
            )
            .unwrap();
            compare(&row, &result, &errors).unwrap();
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
                counts.0 += 1;
            } else {
                if matches!(row.report.completion, Completion::Incomplete(_)) {
                    counts.1 += 1;
                } else {
                    counts.2 += 1;
                }
                let mut wrong = snapshots;
                wrong.last_mut().unwrap().words[4] = Some(0);
                assert!(compare_owner(n, &expected, &wrong).is_err());
            }
            retained.check().unwrap();
        }
        c.bind_linked_image(&retained.bytes).unwrap();
    }
    assert_eq!(counts, (28, 9, 6));
    assert!(mutated > 0);
}

#[cfg(feature = "own-o0-bulk-stream-linked")]
mod linked {
    use super::*;
    use crate::o0::typed_vector_runtime_binding::{
        RuntimeCorrespondence, bind_bulk_stream_runtime,
    };
    use rable_semantics::{
        bulk_stream_reference::BulkResponse,
        byte_vec::{ReleaseOutcome, ReserveOutcome},
    };
    use stream_machine::{BulkPendingStop, BulkTrace};
    /// Independent correspondence for one caller-supplied finite schedule.
    /// No path, permission transition or execution function. Incomplete
    /// observations intentionally carry no reusable linked image.
    #[derive(Debug)]
    pub struct OwnBulkStreamLinkedModel<'proof> {
        proof: &'proof rable_logic::VerifiedBulkStreamLoop,
        reserve: ReserveOutcome,
        responses: Vec<OwnedResponse>,
        report: source::Report,
        trace: BulkTrace,
        runtime: RuntimeCorrespondence,
        cutpoints: usize,
        complete_image: Option<Box<[u8]>>,
        #[cfg(feature = "own-o0-bulk-stream-nonexec")]
        replay: Option<SealedReplay>,
    }

    #[cfg(feature = "own-o0-bulk-stream-nonexec")]
    #[derive(Debug)]
    struct SealedReplay {
        runtime: Box<[u8]>,
        snapshots: Vec<Snapshot>,
    }

    #[derive(Debug, Eq, PartialEq)]
    enum OwnedResponse {
        Data(Vec<u8>),
        Eof,
        Error,
    }

    impl OwnedResponse {
        fn from_source(r: BulkResponse<'_>) -> Self {
            match r {
                BulkResponse::Data(data) => Self::Data(data.to_vec()),
                BulkResponse::Eof => Self::Eof,
                BulkResponse::Error => Self::Error,
            }
        }
        fn equals(&self, r: BulkResponse<'_>) -> bool {
            match (self, r) {
                (Self::Data(a), BulkResponse::Data(b)) => a == b,
                (Self::Eof, BulkResponse::Eof) | (Self::Error, BulkResponse::Error) => true,
                _ => false,
            }
        }
    }

    impl OwnBulkStreamLinkedModel<'_> {
        pub fn source_report(&self) -> &source::Report {
            &self.report
        }
        /// Actual committed decoded transfers and (on an incomplete
        /// schedule) the exact typed pre-transfer stop.
        pub fn machine_trace(&self) -> &BulkTrace {
            &self.trace
        }

        pub fn compared_cutpoints(&self) -> usize {
            self.cutpoints
        }
        /// Data only. This is the exact read-back image held during one
        /// complete observation, not publication or universal validation.
        pub fn modeled_complete_image(&self) -> Option<&[u8]> {
            self.complete_image.as_deref()
        }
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
        /// Readback must match the exact original finite-model image;
        /// incomplete schedules can never authorize a linked readback.
        pub fn check_readback(
            &self,
            proof: &rable_logic::VerifiedBulkStreamLoop,
            reserve: ReserveOutcome,
            reads: &[BulkResponse<'_>],
            candidate: &[u8],
        ) -> R<()> {
            self.check_binding(proof, reserve, reads)?;
            if self.modeled_complete_image() != Some(candidate) {
                return Err(err("detached or incomplete bulk modeled readback"));
            }
            Ok(())
        }
        /// Rerun independent actual code/model comparison on the exact retained
        /// image. There is no relink, recompile or new outcome supplied by
        /// the caller. A previously completed schedule is necessary, not
        /// sufficient for native admission.
        #[cfg(feature = "own-o0-bulk-stream-nonexec")]
        pub(super) fn replay_original(
            &self,
            proof: &rable_logic::VerifiedBulkStreamLoop,
            reserve: ReserveOutcome,
            reads: &[BulkResponse<'_>],
        ) -> R<()> {
            self.check_binding(proof, reserve, reads)?;
            let image = self
                .modeled_complete_image()
                .ok_or_else(|| err("incomplete bulk schedule has no capture authority"))?;
            let sealed = self
                .replay
                .as_ref()
                .ok_or_else(|| err("bulk original replay seal absent"))?;
            let c = Candidate::build(proof)?;
            let points = probes(&c)?;
            c.validate_fixed_runtime(&sealed.runtime)?;
            c.bind_linked_image(image)?;
            if bind_bulk_stream_runtime(&sealed.runtime, image)? != self.runtime {
                return Err(err("bulk replay runtime correspondence differs"));
            }
            let mut history = vec![];
            let report = source::observe_checked_bulk_stream(
                proof.plan(),
                source::Schedule {
                    reserve,
                    reads,
                    release: ReleaseOutcome::Released,
                },
                65_536,
                &mut |event, prefix| history.push((event, prefix.cloned())),
            )
            .map_err(|why| err(&format!("bulk replay source rejection {why:?}")))?;
            if report != self.report || !matches!(report.completion, Completion::Returned(_)) {
                return Err(err("bulk replay complete source observation differs"));
            }
            let machine_reads: Vec<_> = reads
                .iter()
                .map(|r| match r {
                    BulkResponse::Data(b) => BulkStdin::Data(b),
                    BulkResponse::Eof => BulkStdin::Eof,
                    BulkResponse::Error => BulkStdin::Error,
                })
                .collect();
            let n = proof.plan().limit;
            let evidence = stream_machine::canonical_bulk_with_trace(
                image,
                FUEL,
                BulkStreamPolicy {
                    reads: &machine_reads,
                    max_bytes: n,
                    allow_mmap_at_most: if reserve == ReserveOutcome::Available {
                        n
                    } else {
                        0
                    },
                },
                &points,
            )?;
            if evidence.result.is_err()
                || evidence.trace != self.trace
                || evidence.snapshots != sealed.snapshots
                || evidence.snapshots.len() != self.cutpoints
            {
                return Err(err("bulk replay decoded history or completion differs"));
            }
            compare_report(&report, &evidence.result, &read_errors(image)?)?;
            compare_trace(n, &report, &evidence.trace)?;
            compare_owner(n, &history, &evidence.snapshots)
        }
        pub fn check_binding(
            &self,
            proof: &rable_logic::VerifiedBulkStreamLoop,
            reserve: ReserveOutcome,
            reads: &[BulkResponse<'_>],
        ) -> R<()> {
            if !std::ptr::eq(self.proof, proof)
                || self.reserve != reserve
                || self.responses.len() != reads.len()
                || self.responses.iter().zip(reads).any(|(a, b)| !a.equals(*b))
            {
                return Err(err("detached original bulk proof or finite schedule"));
            }
            Ok(())
        }
    }

    pub(in super::super) fn compare_trace(n: u64, report: &Report, trace: &BulkTrace) -> R<()> {
        if report.total != trace.total || report.reads.len() != trace.reads.len() {
            return Err(err("actual committed bulk transcript extent differs"));
        }
        for (s, m) in report.reads.iter().zip(&trace.reads) {
            let response = match s.response {
                ResponseKind::Data => BulkResponseKind::Data,
                ResponseKind::Eof => BulkResponseKind::Eof,
                ResponseKind::Error => BulkResponseKind::Error,
            };
            if (
                response,
                s.requested,
                s.actual,
                s.status,
                s.bytes.as_slice(),
            ) != (
                m.response,
                m.requested,
                m.actual,
                m.status,
                m.bytes.as_slice(),
            ) {
                return Err(err("actual committed bulk transcript differs"));
            }
        }
        let index = report.reads.len() as u64;
        let pending = match report.completion {
            Completion::Returned(_) => None,
            Completion::Incomplete(Incomplete::MissingReadResponse) => {
                Some(BulkPendingStop::Missing {
                    index,
                    requested: n
                        .checked_sub(report.total)
                        .ok_or_else(|| err("source pending extent"))?,
                })
            }
            Completion::Fault(Fault::MalformedData { requested, actual }) => {
                Some(BulkPendingStop::Malformed {
                    index,
                    requested,
                    actual,
                })
            }
            _ => return Err(err("unsupported source completion")),
        };
        if pending != trace.pending {
            return Err(err(
                "actual typed pending bulk response differs from source",
            ));
        }
        Ok(())
    }

    /// The caller cannot supply runtime bytes, symbol addresses, an output
    /// path, a replacement source result, or a backend alternative.
    pub fn model_experimental_own_bulk_stream_linked<'proof>(
        proof: &'proof rable_logic::VerifiedBulkStreamLoop,
        reserve: ReserveOutcome,
        reads: &[BulkResponse<'_>],
    ) -> R<OwnBulkStreamLinkedModel<'proof>> {
        let n = proof.plan().limit;
        let payload = reads
            .iter()
            .try_fold(0usize, |total, r| {
                total.checked_add(match r {
                    BulkResponse::Data(b) => b.len(),
                    BulkResponse::Eof | BulkResponse::Error => 0,
                })
            })
            .ok_or_else(|| err("bulk schedule payload overflow"))?;
        if !matches!(reserve, ReserveOutcome::Available | ReserveOutcome::Denied)
            || n > rable_mir::bulk_stream_loop::MAX_BULK_BYTES
            || reads.len() as u64 > n + 2
            || payload as u64 > 2 * n + 2
        {
            return Err(err("finite bulk schedule outside bounded model envelope"));
        }
        let c = Candidate::build(proof)?;
        let points = probes(&c)?;
        let mut history = vec![];
        let report = source::observe_checked_bulk_stream(
            proof.plan(),
            source::Schedule {
                reserve,
                reads,
                release: ReleaseOutcome::Released,
            },
            65_536,
            &mut |event, prefix| history.push((event, prefix.cloned())),
        )
        .map_err(|why| err(&format!("checked source rejected: {why:?}")))?;
        if !matches!(
            report.completion,
            Completion::Returned(_)
                | Completion::Incomplete(Incomplete::MissingReadResponse)
                | Completion::Fault(Fault::MalformedData { .. })
        ) {
            return Err(err("source stopped outside original modeled outcomes"));
        }
        let runtime = crate::buffer_link::compile_stream_runtime()?;
        let retained = Retained::link(&c, &runtime)?;
        retained.check()?;
        let facts = bind_bulk_stream_runtime(&runtime, &retained.bytes)?;
        let errors = read_errors(&retained.bytes)?;
        let machine_reads: Vec<_> = reads
            .iter()
            .map(|r| match r {
                BulkResponse::Data(b) => BulkStdin::Data(b),
                BulkResponse::Eof => BulkStdin::Eof,
                BulkResponse::Error => BulkStdin::Error,
            })
            .collect();
        let stream_machine::CanonicalBulkTraceRun {
            result: actual,
            snapshots,
            trace,
        } = stream_machine::canonical_bulk_with_trace(
            &retained.bytes,
            FUEL,
            BulkStreamPolicy {
                reads: &machine_reads,
                max_bytes: n,
                allow_mmap_at_most: if reserve == ReserveOutcome::Available {
                    n
                } else {
                    0
                },
            },
            &points,
        )?;
        compare_report(&report, &actual, &errors)?;
        compare_trace(n, &report, &trace)?;
        compare_owner(n, &history, &snapshots)?;
        retained.check()?;
        c.bind_linked_image(&retained.bytes)?;
        if bind_bulk_stream_runtime(&runtime, &retained.bytes)? != facts {
            return Err(err("retained runtime correspondence drift"));
        }
        let readback = retained.readback_and_close()?;
        let result = OwnBulkStreamLinkedModel {
            proof,
            reserve,
            responses: reads
                .iter()
                .copied()
                .map(OwnedResponse::from_source)
                .collect(),
            report,
            trace,
            runtime: facts,
            cutpoints: snapshots.len(),
            complete_image: actual.is_ok().then_some(readback),
            #[cfg(feature = "own-o0-bulk-stream-nonexec")]
            replay: actual.is_ok().then_some(SealedReplay {
                runtime: runtime.into_boxed_slice(),
                snapshots,
            }),
        };
        result.check_binding(proof, reserve, reads)?;
        Ok(result)
    }
}
#[cfg(feature = "own-o0-bulk-stream-native-preflight")]
pub(super) use linked::compare_trace;
#[cfg(feature = "own-o0-bulk-stream-linked")]
pub use linked::{OwnBulkStreamLinkedModel, model_experimental_own_bulk_stream_linked};
#[cfg(feature = "own-o0-bulk-stream-nonexec")]
#[path = "implicit_bulk_nonexec.rs"]
mod nonexec;
#[cfg(feature = "own-o0-bulk-stream-nonexec")]
pub use nonexec::OwnBulkStreamOutputDirectory;

#[cfg(all(test, feature = "own-o0-bulk-stream-linked"))]
#[test]
fn actual_bulk_runtime_binding_rejects_body_state_and_call_relocation_mutations() {
    use crate::o0::typed_vector_runtime_binding::bind_bulk_stream_runtime;
    use object_reader::{Object, ObjectSection, ObjectSymbol};

    const SOURCE: &str =
        include_str!("../../../rable-mir/tests/fixtures/byte-buffer/bulk-stream-loop.rb");
    let ast = rable_syntax::parse(&SOURCE.replace("4096", "5")).unwrap();
    let original = rable_mir::bulk_stream_loop::lower_source(&ast).unwrap();
    let proof = rable_logic::verify_bounded_bulk_stream(&original).unwrap();
    let c = Candidate::build(&proof).unwrap();
    let runtime = crate::buffer_link::compile_stream_runtime().unwrap();
    let held = Retained::link(&c, &runtime).unwrap();
    let facts = bind_bulk_stream_runtime(&runtime, &held.bytes).unwrap();
    assert_eq!(facts.state_bytes, 520);
    let linked = object_reader::File::parse(held.bytes.as_slice()).unwrap();
    let offset = |name: &str| {
        let s = linked.symbols().find(|s| s.name() == Ok(name)).unwrap();
        let sec = linked.section_by_index(s.section_index().unwrap()).unwrap();
        usize::try_from(sec.file_range().unwrap().0 + s.address() - sec.address()).unwrap()
    };
    let state = linked
        .symbols()
        .find(|s| s.name().is_ok_and(|n| n.ends_with("STATE")))
        .unwrap();
    let name = state.name().unwrap();
    for at in [offset(name), offset("rable_buffer_read_stdin")] {
        let mut bad = held.bytes.clone();
        bad[at] ^= 1;
        assert!(bind_bulk_stream_runtime(&runtime, &bad).is_err());
    }
    let at = offset("rable_main") + c.emission().read.opcode + 1;
    let mut bad = held.bytes.clone();
    bad[at] ^= 1;
    assert!(c.bind_linked_image(&bad).is_err());
    held.check().unwrap();
}
