//! Explicit normal model and immutable linked-data gate for the original bounded byte resource
//! graph. The original source, role reference and decoded graph observer are
//! reused; a fixture name or source equality supplies no admission authority.
use super::{PreparedGraphFixture, RetainedGraphImage, check, retain_graph_image};
use crate::{OwnO0Error, buffer_link, link_parts, o0::resource_reloc::Candidate};
use rable_logic::PreparedBoundedResourceGraph;
use rable_semantics::{
    ResourceFixtureAllocation as A, ResourceGraphEvent, resource_plan_reference as role,
    resource_reference as source,
};
use std::{
    collections::BTreeSet,
    fs::{File, Permissions},
    os::unix::fs::PermissionsExt,
};

const FUEL: u64 = 65_536;
const EXHAUSTED: &str = "resource fixture allocation schedule exhausted (inconclusive)";
fn err(reason: &str) -> String {
    format!("own O0 bounded byte resource: {reason}")
}

/// The exact source/role/decoded matched full event sequence, or a shorter
/// schedule with independently agreed reserve exhaustion. The latter is a
/// typed negative classification, not a decoded partial trace or a return.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum OwnO0ByteResourceOutcome {
    Returned {
        result: u8,
        consumed: usize,
        events: Vec<ResourceGraphEvent>,
        retired: Vec<u64>,
        accepted_owners: Vec<(u64, usize, u64)>,
    },
    MissingReserveResponse {
        consumed: usize,
        diagnostic: String,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OwnO0ByteResourceHistory {
    schedule: Vec<A>,
    outcome: OwnO0ByteResourceOutcome,
}
impl OwnO0ByteResourceHistory {
    pub fn schedule(&self) -> &[A] {
        &self.schedule
    }
    pub fn outcome(&self) -> &OwnO0ByteResourceOutcome {
        &self.outcome
    }
}

/// One exact sealed PreparedBoundedResourceGraph and its complete bounded
/// schedule inventory. This is report data only: no linked bytes, image
/// handle, user path, producer fallback or native-ready execution authority.
/// The original compiler-owned storage runtime's code relocations, STATE and
/// loader visibility are bound; the compiler itself remains trusted and
/// nonexecuted unwind metadata is not a full CIE/FDE rewrite certificate.
#[derive(Debug)]
pub struct OwnO0ByteResourceModelReport<'g, 'p, 'v> {
    proof: &'g PreparedBoundedResourceGraph<'p, 'v>,
    growth_bound: usize,
    histories: Vec<OwnO0ByteResourceHistory>,
    statuses: BTreeSet<u8>,
    runtime: (usize, usize, usize, usize, u64, usize),
}
impl OwnO0ByteResourceModelReport<'_, '_, '_> {
    pub fn check_binding(
        &self,
        proof: &PreparedBoundedResourceGraph<'_, '_>,
    ) -> Result<(), OwnO0Error> {
        if !std::ptr::eq(self.proof, proof) {
            return Err(OwnO0Error::BindingRejected(err("original graph differs")));
        }
        Ok(())
    }
    pub fn histories(&self) -> &[OwnO0ByteResourceHistory] {
        &self.histories
    }
    /// Number of exact full length-K schedules and all shorter schedules.
    pub fn history_counts(&self) -> (usize, usize) {
        let full = self
            .histories
            .iter()
            .filter(|h| h.schedule.len() == self.growth_bound)
            .count();
        (full, self.histories.len() - full)
    }
    pub fn checked_statuses(&self) -> &BTreeSet<u8> {
        &self.statuses
    }
    /// Functions, PC32, absolute32, signed absolute32, STATE bytes, and
    /// original read-only unwind metadata references from the actual binder.
    pub fn runtime_correspondence_counts(&self) -> (usize, usize, usize, usize, u64, usize) {
        self.runtime
    }
}

fn complete(
    fixture: &PreparedGraphFixture<'_, '_, '_>,
    schedule: &[A],
) -> Result<OwnO0ByteResourceOutcome, String> {
    let evidence = check::check_history(fixture, schedule)?;
    Ok(OwnO0ByteResourceOutcome::Returned {
        result: evidence.result,
        consumed: evidence.consumed,
        events: evidence.events,
        retired: evidence.retired,
        accepted_owners: evidence.accepted,
    })
}

fn exact_exhaustion(actual: &str) -> bool {
    actual == EXHAUSTED
        || actual
            .strip_prefix(EXHAUSTED)
            .and_then(|s| s.strip_prefix(" at 0x"))
            .and_then(|s| s.strip_suffix(" (Syscall)"))
            .is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_hexdigit()))
}

fn shorter(
    fixture: &PreparedGraphFixture<'_, '_, '_>,
    schedule: &[A],
) -> Result<OwnO0ByteResourceOutcome, String> {
    let plan = fixture.graph.prepared_plan().verified_plan().plan();
    let choices = check::responses(schedule);
    let reference = source::run_detailed(plan.source(), &choices, FUEL)
        .map_err(|why| format!("source reference rejected graph: {why:?}"))?;
    match reference.report.completion {
        source::Completion::Returned(_) => complete(fixture, schedule),
        source::Completion::Incomplete(source::Incomplete::MissingReserveResponse) => {
            let roles = role::run(plan, &choices, FUEL)
                .map_err(|why| format!("role reference rejected graph: {why:?}"))?;
            if reference.report.reserves_consumed != schedule.len()
                || roles.reserves_consumed != schedule.len()
                || roles.completion
                    != role::Completion::Incomplete(role::Incomplete::MissingReserveResponse)
            {
                return Err(err("source/role missing reserve classification differs"));
            }
            // Neither arbitrary rejection nor a returned ELF can serve as
            // missing-response evidence, even for the same final status.
            let diagnostic = fixture
                .observe(schedule)
                .err()
                .filter(|s| exact_exhaustion(s))
                .ok_or_else(|| err("decoded result is not exact missing allocation response"))?;
            Ok(OwnO0ByteResourceOutcome::MissingReserveResponse {
                consumed: schedule.len(),
                diagnostic,
            })
        }
        _ => Err(err(
            "short source history is neither ordinary nor missing reserve",
        )),
    }
}

// A single exhaustive schedule comparator is used by normal reporting and
// by immutable-artifact replay. Only a completed full history contributes
// a status; short exhaustion retains its exact negative diagnostic.
fn compare_all<'g, 'p, 'v>(
    fixture: &PreparedGraphFixture<'g, 'p, 'v>,
    runtime: (usize, usize, usize, usize, u64, usize),
    mut check_boundary: impl FnMut() -> Result<(), OwnO0Error>,
) -> Result<OwnO0ByteResourceModelReport<'g, 'p, 'v>, OwnO0Error> {
    let proof = fixture.graph;
    let k = proof.entry_bound().positive_reserve_sites;
    let mut histories = Vec::new();
    let mut statuses = BTreeSet::new();
    let mut shorter_statuses = BTreeSet::new();
    for width in (0..=k).rev() {
        for mask in 0..(1usize << width) {
            let schedule = (0..width)
                .rev()
                .map(|bit| {
                    if mask & (1usize << bit) == 0 {
                        A::Denied
                    } else {
                        A::Available
                    }
                })
                .collect::<Vec<_>>();
            check_boundary()?;
            let outcome = if width == k {
                complete(fixture, &schedule)
            } else {
                shorter(fixture, &schedule)
            }
            .map_err(OwnO0Error::ModelRejected)?;
            check_boundary()?;
            if let OwnO0ByteResourceOutcome::Returned { result, .. } = &outcome {
                if width == k {
                    statuses.insert(*result);
                } else {
                    shorter_statuses.insert(*result);
                }
            }
            histories.push(OwnO0ByteResourceHistory { schedule, outcome });
        }
    }
    let report = OwnO0ByteResourceModelReport {
        proof,
        growth_bound: k,
        histories,
        statuses,
        runtime,
    };
    if report.history_counts() != (1usize << k, (1usize << k) - 1)
        || !shorter_statuses.is_subset(&report.statuses)
        || report.statuses.is_empty()
    {
        return Err(OwnO0Error::ModelRejected(err(
            "exact schedule inventory differs",
        )));
    }
    report.check_binding(proof)?;
    Ok(report)
}

struct Checked<'g, 'p, 'v> {
    held: RetainedGraphImage,
    directory_file: File,
    bytes: Vec<u8>,
    runtime: Vec<u8>,
    report: OwnO0ByteResourceModelReport<'g, 'p, 'v>,
}

fn checked_model_candidate<'g, 'p, 'v>(
    proof: &'g PreparedBoundedResourceGraph<'p, 'v>,
) -> Result<Checked<'g, 'p, 'v>, OwnO0Error> {
    let bound = proof.entry_bound();
    let k = bound.positive_reserve_sites;
    if proof.prepared_plan().capacity_limit() != 64
        || k > 3
        || bound.trace_events > 4096
        || bound.call_depth > 8
    {
        return Err(OwnO0Error::RouteRejected(err(
            "outside exact bounded byte resource graph",
        )));
    }
    let candidate = Candidate::build(proof).map_err(OwnO0Error::RouteRejected)?;
    candidate
        .check(proof)
        .map_err(OwnO0Error::BindingRejected)?;
    let runtime =
        buffer_link::compile_buffer_runtime(false, false).map_err(OwnO0Error::BindingRejected)?;
    candidate
        .validate_fixed_runtime(&runtime)
        .map_err(OwnO0Error::BindingRejected)?;
    let directory = tempfile::Builder::new()
        .permissions(Permissions::from_mode(0o700))
        .tempdir()
        .map_err(|e| OwnO0Error::BindingRejected(e.to_string()))?;
    let directory_file =
        File::open(directory.path()).map_err(|why| OwnO0Error::BindingRejected(why.to_string()))?;
    let path = directory.path().join("private-own-o0-resource-model");
    link_parts(candidate.object(), Some(&runtime), None, &path)
        .map_err(OwnO0Error::BindingRejected)?;
    let (held, bytes) =
        retain_graph_image(directory, &path).map_err(OwnO0Error::BindingRejected)?;
    let fixture = PreparedGraphFixture {
        graph: proof,
        bytes,
        entry: u16::try_from(proof.entry())
            .map_err(|e| OwnO0Error::RouteRejected(e.to_string()))?,
        frames: candidate.frames().to_vec(),
    };
    let runtime_facts = candidate
        .bind_fixed_runtime_image(&runtime, &fixture.bytes)
        .map_err(OwnO0Error::BindingRejected)?;
    held.check_private_directory(&directory_file)
        .map_err(OwnO0Error::BindingRejected)?;
    let report = compare_all(&fixture, runtime_facts, || {
        held.check_private_directory(&directory_file)
            .map_err(OwnO0Error::BindingRejected)?;
        held.check(&fixture.bytes)
            .map_err(OwnO0Error::BindingRejected)?;
        candidate
            .bind_linked_image(&fixture.bytes)
            .map_err(OwnO0Error::BindingRejected)
    })?;
    held.check(&fixture.bytes)
        .map_err(OwnO0Error::BindingRejected)?;
    if candidate
        .bind_fixed_runtime_image(&runtime, &fixture.bytes)
        .map_err(OwnO0Error::BindingRejected)?
        != runtime_facts
    {
        return Err(OwnO0Error::BindingRejected(err(
            "runtime correspondence changed",
        )));
    }
    held.check_private_directory(&directory_file)
        .map_err(OwnO0Error::BindingRejected)?;
    Ok(Checked {
        held,
        directory_file,
        bytes: fixture.bytes,
        runtime,
        report,
    })
}

/// Compare all full and all shorter binary allocation responses using one
/// private exact linked image. This is the original verified bounded graph,
/// with up to 3 reserve responses, depth 8, 64 byte capacity, and existing
/// frame/trace limits. Unsupported graphs are never retried with another
/// compiler. No external schedules/bytes/path or generated process can
/// enter this report-only gate.
pub fn validate_experimental_own_byte_resource_model<'g, 'p, 'v>(
    proof: &'g PreparedBoundedResourceGraph<'p, 'v>,
) -> Result<OwnO0ByteResourceModelReport<'g, 'p, 'v>, OwnO0Error> {
    Ok(checked_model_candidate(proof)?.report)
}

/// Immutable linked model data for one original sealed bounded byte resource
/// graph. This is not a native-ready token: no path, publication, execution,
/// alternate producer or caller-supplied runtime is provided. The trusted
/// compiler-owned plain runtime remains the base of relocation correspondence.
pub struct OwnO0ByteResourceLinkedArtifact<'g, 'p, 'v> {
    proof: &'g PreparedBoundedResourceGraph<'p, 'v>,
    runtime: Box<[u8]>,
    original_runtime: Box<[u8]>,
    bytes: Box<[u8]>,
    readback: Box<[u8]>,
    report: OwnO0ByteResourceModelReport<'g, 'p, 'v>,
    report_seal: OwnO0ByteResourceModelReport<'g, 'p, 'v>,
}
impl std::fmt::Debug for OwnO0ByteResourceLinkedArtifact<'_, '_, '_> {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        out.debug_struct("OwnO0ByteResourceLinkedArtifact")
            .field("byte_len", &self.bytes.len())
            .field("report", &self.report)
            .finish_non_exhaustive()
    }
}
impl<'g, 'p, 'v> OwnO0ByteResourceModelReport<'g, 'p, 'v> {
    fn sealed_copy(&self) -> Self {
        Self {
            proof: self.proof,
            growth_bound: self.growth_bound,
            histories: self.histories.clone(),
            statuses: self.statuses.clone(),
            runtime: self.runtime,
        }
    }
    fn same_evidence(&self, other: &OwnO0ByteResourceModelReport<'_, '_, '_>) -> bool {
        std::ptr::eq(self.proof, other.proof)
            && self.growth_bound == other.growth_bound
            && self.histories == other.histories
            && self.statuses == other.statuses
            && self.runtime == other.runtime
    }
}
impl<'g, 'p, 'v> OwnO0ByteResourceLinkedArtifact<'g, 'p, 'v> {
    /// Immutable whole image used by the original exact bounded model gate.
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }
    pub fn report(&self) -> &OwnO0ByteResourceModelReport<'g, 'p, 'v> {
        &self.report
    }

    /// Check exact original proof and policy inventory, whole image/runtime
    /// readback, recreate original caller/descriptor, bind startup and plain
    /// runtime and replay the independent source/role/decoded history gate on
    /// these same immutable bytes. No relink or generated process is needed.
    pub fn check_binding(
        &self,
        proof: &PreparedBoundedResourceGraph<'_, '_>,
    ) -> Result<(), OwnO0Error> {
        self.report.check_binding(proof)?;
        let bound = proof.entry_bound();
        let k = bound.positive_reserve_sites;
        if !std::ptr::eq(self.proof, proof)
            || proof.prepared_plan().capacity_limit() != 64
            || k > 3
            || bound.trace_events > 4096
            || bound.call_depth > 8
            || self.bytes.is_empty()
            || self.bytes != self.readback
            || self.runtime != self.original_runtime
            || !self.report.same_evidence(&self.report_seal)
            || self.report.growth_bound != k
            || self.report.history_counts() != (1usize << k, (1usize << k) - 1)
        {
            return Err(OwnO0Error::BindingRejected(err(
                "retained graph, policy, whole bytes/runtime or report differs",
            )));
        }
        let candidate = Candidate::build(self.proof).map_err(OwnO0Error::BindingRejected)?;
        candidate
            .check(proof)
            .map_err(OwnO0Error::BindingRejected)?;
        let runtime = candidate
            .bind_fixed_runtime_image(&self.runtime, &self.bytes)
            .map_err(OwnO0Error::BindingRejected)?;
        if runtime != self.report.runtime {
            return Err(OwnO0Error::BindingRejected(err(
                "retained plain runtime differs from report",
            )));
        }
        let fixture = PreparedGraphFixture {
            graph: self.proof,
            bytes: self.bytes.to_vec(),
            entry: u16::try_from(proof.entry())
                .map_err(|why| OwnO0Error::BindingRejected(why.to_string()))?,
            frames: candidate.frames().to_vec(),
        };
        let replay = compare_all(&fixture, runtime, || {
            candidate
                .bind_linked_image(&fixture.bytes)
                .map_err(OwnO0Error::BindingRejected)
        })?;
        if !self.report.same_evidence(&replay)
            || candidate
                .bind_fixed_runtime_image(&self.runtime, &fixture.bytes)
                .map_err(OwnO0Error::BindingRejected)?
                != runtime
        {
            return Err(OwnO0Error::BindingRejected(err(
                "retained graph history replay or runtime differs",
            )));
        }
        Ok(())
    }
}

/// Return immutable data from the same complete bounded report gate, only
/// after independent held-inode readback and checked private directory cleanup.
pub fn compile_experimental_own_byte_resource_linked<'g, 'p, 'v>(
    proof: &'g PreparedBoundedResourceGraph<'p, 'v>,
) -> Result<OwnO0ByteResourceLinkedArtifact<'g, 'p, 'v>, OwnO0Error> {
    let Checked {
        held,
        directory_file,
        bytes,
        runtime,
        report,
    } = checked_model_candidate(proof)?;
    let readback = held
        .readback_and_close(&bytes, directory_file)
        .map_err(OwnO0Error::BindingRejected)?;
    let runtime = runtime.into_boxed_slice();
    let report_seal = report.sealed_copy();
    let artifact = OwnO0ByteResourceLinkedArtifact {
        proof,
        original_runtime: runtime.clone(),
        runtime,
        bytes: bytes.into_boxed_slice(),
        readback: readback.into_boxed_slice(),
        report,
        report_seal,
    };
    artifact.check_binding(proof)?;
    Ok(artifact)
}

#[cfg(test)]
mod artifact_tests {
    use super::*;
    use object_reader::{Object, ObjectSection, ObjectSymbol, SymbolKind, read::elf::ElfFile64};
    use rable_logic::{
        prepare_bounded_resource_graph, prepare_closed_resource_plan, verify_resource_program,
    };
    #[test]
    fn exact_byte_resource_linked_artifact_rejects_detached_and_changed_evidence_no_launch() {
        let text = "#[verified] fn main()->u8 effects [Alloc] ensures{result==17 || result==42}{let mut v:Vec<u8>=vec_empty::<u8>();let ok:bool=vec_try_reserve(&mut v,1);if ok {} else {vec_drop(v);return 17;} let pushed:bool=vec_try_push(&mut v,73);if pushed {} else {vec_drop(v);return 99;} vec_drop(v);return 42;}";
        let source =
            rable_mir::resource_program::lower_source(&rable_syntax::parse(text).unwrap()).unwrap();
        let verified = verify_resource_program(&source).unwrap();
        let prepared = prepare_closed_resource_plan(verified.execution_plan().unwrap()).unwrap();
        let graph = prepare_bounded_resource_graph(&prepared).unwrap();
        let detached = prepare_bounded_resource_graph(&prepared).unwrap();
        let mut a = compile_experimental_own_byte_resource_linked(&graph).unwrap();
        let b = compile_experimental_own_byte_resource_linked(&detached).unwrap();
        assert_eq!(a.report.checked_statuses(), b.report.checked_statuses());
        assert!(a.check_binding(&detached).is_err());
        let offset = |raw: &[u8], name: &str| {
            let file = ElfFile64::<object_reader::Endianness>::parse(raw).unwrap();
            let sym = file.symbols().find(|s| s.name() == Ok(name)).unwrap();
            let sec = file.section_by_index(sym.section_index().unwrap()).unwrap();
            usize::try_from(sec.file_range().unwrap().0 + sym.address() - sec.address()).unwrap()
        };
        let state_name = {
            let file = ElfFile64::<object_reader::Endianness>::parse(&*a.runtime).unwrap();
            file.symbols()
                .find(|s| s.kind() == SymbolKind::Data && s.is_definition())
                .unwrap()
                .name()
                .unwrap()
                .to_owned()
        };
        a.bytes[0] ^= 1;
        assert!(a.check_binding(&graph).is_err());
        a.bytes[0] ^= 1;
        let at = offset(&a.runtime, "rable_buffer_write");
        a.runtime[at] ^= 1;
        assert!(a.check_binding(&graph).is_err());
        a.original_runtime[at] ^= 1;
        assert!(a.check_binding(&graph).is_err());
        a.runtime[at] ^= 1;
        a.original_runtime[at] ^= 1;
        for at in [
            offset(a.bytes(), "rable_main"),
            offset(a.bytes(), "_start") + 1,
            offset(a.bytes(), "rable_buffer_write"),
            offset(a.bytes(), &state_name) + 512,
        ] {
            a.bytes[at] ^= 1;
            a.readback[at] ^= 1;
            assert!(a.check_binding(&graph).is_err());
            a.bytes[at] ^= 1;
            a.readback[at] ^= 1;
        }
        // Both immutable runtime copies agree, but another runtime mode is
        // still neither the original exact export/relocation set nor STATE.
        let alternate = buffer_link::compile_buffer_runtime(true, false)
            .unwrap()
            .into_boxed_slice();
        let original = std::mem::replace(&mut a.runtime, alternate.clone());
        let original_seal = std::mem::replace(&mut a.original_runtime, alternate);
        assert!(a.check_binding(&graph).is_err());
        a.runtime = original;
        a.original_runtime = original_seal;
        let report = std::mem::replace(&mut a.report, b.report);
        assert!(a.check_binding(&graph).is_err());
        a.report = report;
        let evidence = a.report.sealed_copy();
        for report in [&mut a.report, &mut a.report_seal] {
            let events = report
                .histories
                .iter_mut()
                .find_map(|h| match &mut h.outcome {
                    OwnO0ByteResourceOutcome::Returned { events, .. } => Some(events),
                    _ => None,
                })
                .unwrap();
            assert!(events.pop().is_some());
        }
        // The paired report copies agree, so rejection requires the replay.
        assert!(a.report.same_evidence(&a.report_seal));
        assert!(a.check_binding(&graph).is_err());
        a.report = evidence.sealed_copy();
        a.report_seal = evidence.sealed_copy();
        for report in [&mut a.report, &mut a.report_seal] {
            let diagnostic = report
                .histories
                .iter_mut()
                .find_map(|h| match &mut h.outcome {
                    OwnO0ByteResourceOutcome::MissingReserveResponse { diagnostic, .. } => {
                        Some(diagnostic)
                    }
                    _ => None,
                })
                .unwrap();
            diagnostic.push_str(" changed");
        }
        assert!(a.report.same_evidence(&a.report_seal));
        assert!(a.check_binding(&graph).is_err());
        a.report = evidence.sealed_copy();
        a.report_seal = evidence;
        a.check_binding(&graph).unwrap();
    }
}
