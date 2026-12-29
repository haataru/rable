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

    /// Validate one original canonical stream proof (N<=64) with a finite
    /// explicit response prefix. Requires the existing compiler-owned
    /// rustc/as/ld tooling and private temporary link storage. The resulting
    /// image is decoded only; no generated process, caller-selected files,
    /// alternate producer, or output publication is involved.
    pub fn validate_experimental_own_scalar_stream<'proof>(
        proof: &'proof VerifiedStreamLoop,
        policy: OwnO0ScalarStreamPolicy,
    ) -> Result<OwnO0ScalarStreamModelReport<'proof>, OwnO0Error> {
        let n = proof.plan().limit;
        if n > rable_mir::stream_loop::MAX_READS || policy.reads.len() as u64 > n + 2 {
            return Err(OwnO0Error::RouteRejected(
                "canonical scalar stream finite policy exceeds original bound".into(),
            ));
        }
        let c = Candidate::build(proof).map_err(OwnO0Error::RouteRejected)?;
        let probes = probes(&c).map_err(OwnO0Error::RouteRejected)?;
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
        Ok(answer)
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
}
#[cfg(feature = "own-o0-scalar-stream-model")]
pub use normal::*;
