//! Explicit normal report-only gate for the original bounded byte resource
//! graph. The original source, role reference and decoded graph observer are
//! reused; a fixture name or source equality supplies no admission authority.
use super::{PreparedGraphFixture, check, retain_graph_image};
use crate::{OwnO0Error, buffer_link, link_parts, o0::resource_reloc::Candidate};
use rable_logic::PreparedBoundedResourceGraph;
use rable_semantics::{
    ResourceFixtureAllocation as A, ResourceGraphEvent, resource_plan_reference as role,
    resource_reference as source,
};
use std::{collections::BTreeSet, fs::Permissions, os::unix::fs::PermissionsExt};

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

/// Compare all full and all shorter binary allocation responses using one
/// private exact linked image. This is the original verified bounded graph,
/// with up to 3 reserve responses, depth 8, 64 byte capacity, and existing
/// frame/trace limits. Uncalled, cyclic or unsupported graphs are never
/// retried with another compiler. No external schedules/bytes/path or
/// generated process can enter this report-only gate.
pub fn validate_experimental_own_byte_resource_model<'g, 'p, 'v>(
    proof: &'g PreparedBoundedResourceGraph<'p, 'v>,
) -> Result<OwnO0ByteResourceModelReport<'g, 'p, 'v>, OwnO0Error> {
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
            held.check(&fixture.bytes)
                .map_err(OwnO0Error::BindingRejected)?;
            candidate
                .bind_linked_image(&fixture.bytes)
                .map_err(OwnO0Error::BindingRejected)?;
            let outcome = if width == k {
                complete(&fixture, &schedule)
            } else {
                shorter(&fixture, &schedule)
            }
            .map_err(OwnO0Error::ModelRejected)?;
            held.check(&fixture.bytes)
                .map_err(OwnO0Error::BindingRejected)?;
            candidate
                .bind_linked_image(&fixture.bytes)
                .map_err(OwnO0Error::BindingRejected)?;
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
    let report = OwnO0ByteResourceModelReport {
        proof,
        growth_bound: k,
        histories,
        statuses,
        runtime: runtime_facts,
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
