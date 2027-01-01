//! Original classified LegacyMap, finite retained-image model comparison.
//! This is report data only. The compiler-owned tier runtime is trusted
//! input: original tier catalog and actual linked runtime text/relocation,
//! initializer, loader and caller/startup are checked before and after all
//! original histories. Not a Rust compiler correctness or unwind rewrite proof.
//! The original report-only endpoint remains separate from the explicit
//! immutable model-data endpoint. Neither grants path/publication/native authority.
use super::{
    experimental::OwnO0Error,
    legacy_heap_map_runtime_binding::{RuntimeCorrespondence, bind_legacy_map_runtime},
    wide_map_abi::Proof,
    wide_map_reloc::WideMapObject,
    wide_map_validate::Retained,
};
use crate::heap_map_compare::{
    FUEL, GateInputs, check_altered_machine_history, classify_source, compare_catalog,
    compare_machine_history, compare_observed_extent, decoded_tier, observe,
    prepare_classified_legacy, schedules, sparse4096_machine_extent,
};
use rable_mir::heap_map_graph::HeapMapTier;
use rable_semantics::{
    HeapMapModelRun, model_closed_heap_map_elf_tier_checked,
    resource_reference::ReserveResponse::{self, Available},
};
use std::collections::BTreeSet;

#[path = "legacy_heap_map_artifact.rs"]
mod artifact;
#[cfg(feature = "own-o0-heap-map-profile")]
pub(super) use artifact::publish_selected_legacy_profile;
pub use artifact::{
    OwnO0LegacyHeapMapLinkedArtifact, compile_experimental_own_legacy_heap_map_linked,
};
type R<T> = Result<T, String>;
fn err(reason: &str) -> String {
    format!("own O0 original LegacyMap model: {reason}")
}

/// The exact supplied allocation schedule and independently compared
/// observation of the same original, private, non-executable image.
#[derive(Debug)]
pub struct OwnO0LegacyHeapMapHistory {
    schedule: Vec<ReserveResponse>,
    outcome: HeapMapModelRun,
}
impl OwnO0LegacyHeapMapHistory {
    pub fn schedule(&self) -> &[ReserveResponse] {
        &self.schedule
    }
    pub fn outcome(&self) -> &HeapMapModelRun {
        &self.outcome
    }
}

/// Model-only evidence for the original minimum-tier legacy source.
/// The measured original runtime/link correspondence and finite histories
/// do not certify Rust compiler correctness or independent unwind rewriting.
/// The report cannot authorize publication or native execution.
#[derive(Debug)]
pub struct OwnO0LegacyHeapMapModelReport<'s> {
    source: &'s str,
    tier: HeapMapTier,
    reserve_bound: usize,
    histories: Vec<OwnO0LegacyHeapMapHistory>,
    full: usize,
    short_complete: usize,
    short_incomplete: usize,
    normal: u8,
    statuses: BTreeSet<u8>,
    sparse_peak: Option<u64>,
    sparse_max_events: Option<usize>,
    runtime: RuntimeCorrespondence,
}
impl OwnO0LegacyHeapMapModelReport<'_> {
    pub fn source(&self) -> &str {
        self.source
    }
    pub fn tier(&self) -> HeapMapTier {
        self.tier
    }
    pub fn reserve_bound(&self) -> usize {
        self.reserve_bound
    }
    pub fn histories(&self) -> &[OwnO0LegacyHeapMapHistory] {
        &self.histories
    }
    /// Full, completed shorter, and missing-response shorter histories.
    pub fn history_counts(&self) -> (usize, usize, usize) {
        (self.full, self.short_complete, self.short_incomplete)
    }
    pub fn normal_status(&self) -> u8 {
        self.normal
    }
    pub fn checked_statuses(&self) -> &BTreeSet<u8> {
        &self.statuses
    }
    /// Source-selected tier marker, function count, PC32/ABS32 text fields,
    /// STATE bytes and original unwind relocation count. Diagnostic facts
    /// only; they grant no executable/artifact authority.
    pub fn runtime_correspondence_counts(&self) -> (Option<u64>, usize, usize, usize, u64, usize) {
        let r = self.runtime;
        (
            r.marker,
            r.functions,
            r.relative,
            r.absolute,
            r.state_bytes,
            r.unwind_relocations,
        )
    }
    /// Maximum transient simultaneous mapping bytes and per-history event
    /// count across the original sparse histories; absent for other tiers.
    pub fn sparse_extents(&self) -> Option<(u64, usize)> {
        self.sparse_peak.zip(self.sparse_max_events)
    }
}

fn compare_retained<'s>(
    source: &'s str,
    inputs: &GateInputs,
    candidate: &WideMapObject<'_>,
    held: &Retained,
    runtime: RuntimeCorrespondence,
) -> R<OwnO0LegacyHeapMapModelReport<'s>> {
    let proof = &inputs.verified;
    let graph = proof.graph();
    let k = graph.positive_reserve_sites();
    let expected_full = 1usize << k;
    if graph.source() != source
        || !matches!(candidate.proof(), Proof::Legacy(p) if std::ptr::eq(p, proof))
        || inputs.histories.len() != expected_full * 2 - 1
        || inputs.histories.len() != proof.histories().len()
    {
        return Err(err(
            "retained original classified source/proof/coverage differs",
        ));
    }
    held.check()?;
    let plan = candidate.bind_linked_image(&held.bytes)?;
    compare_catalog(graph, plan)?;
    let mut wrong_catalog = plan.clone();
    if wrong_catalog.sites.len() < 2 {
        return Err(err("original map create/drop catalog absent"));
    }
    wrong_catalog.sites.swap(0, 1);
    if compare_catalog(graph, &wrong_catalog).is_ok() {
        return Err(err("altered original catalog accepted"));
    }
    for other in [
        HeapMapTier::Slots8,
        HeapMapTier::Slots16,
        HeapMapTier::Slots64,
        HeapMapTier::Slots256,
        HeapMapTier::Slots4096,
    ] {
        if other == graph.tier() {
            continue;
        }
        let wrong_tier = decoded_tier(other);
        // Same order as the original fixed wide independent gate. A dense
        // source outside the sparse work envelope may be rejected before
        // the actual marker is reached; never accept an unspecified error.
        let expected = if plan.sites.len() > wrong_tier.max_sites() {
            "heap map decoded work bound exceeded"
        } else {
            "tier marker"
        };
        if !matches!(
            model_closed_heap_map_elf_tier_checked(&held.bytes, FUEL, plan, &[], wrong_tier),
            Err(e) if e.contains(expected)
        ) {
            return Err(err("cross-tier marker/work bound not rejected exactly"));
        }
    }

    let mut full = 0;
    let mut short_complete = 0;
    let mut short_incomplete = 0;
    let mut normal = None;
    let mut statuses = BTreeSet::new();
    let mut histories = Vec::new();
    let mut sparse_peak = (graph.tier() == HeapMapTier::Slots4096).then_some(0u64);
    let mut sparse_max_events = sparse_peak.map(|_| 0usize);
    for ((_, responses), history) in schedules(k).zip(&inputs.histories) {
        if responses != history.responses {
            return Err(err("exact original allocation schedule order differs"));
        }
        held.check()?;
        let actual = observe(graph, &held.bytes, plan, &responses)?;
        compare_machine_history(graph, plan, history, &actual)?;
        compare_observed_extent(graph, &actual)?;
        let operations = match &actual {
            HeapMapModelRun::Complete(o) => {
                if o.elf.instructions > FUEL {
                    return Err(err("original machine fuel bound exceeded"));
                }
                statuses.insert(o.elf.exit);
                if responses.len() == k {
                    full += 1;
                    if responses.iter().all(|&r| r == Available)
                        && normal.replace(o.elf.exit).is_some()
                    {
                        return Err(err("duplicate original normal schedule"));
                    }
                } else {
                    short_complete += 1;
                }
                &o.operations
            }
            HeapMapModelRun::MissingResponse(o) => {
                if responses.len() == k {
                    return Err(err("original full schedule missing response"));
                }
                short_incomplete += 1;
                &o.operations
            }
        };
        if let (Some(peak), Some(max_events)) = (&mut sparse_peak, &mut sparse_max_events) {
            let (row_peak, row_events) = sparse4096_machine_extent(operations)?;
            *peak = (*peak).max(row_peak);
            *max_events = (*max_events).max(row_events);
        }
        // Keep the accepted observation intact, challenge the actual paired
        // row through the unchanged original mutant comparator.
        check_altered_machine_history(graph, plan, history, actual.clone())?;
        held.check()?;
        histories.push(OwnO0LegacyHeapMapHistory {
            schedule: responses,
            outcome: actual,
        });
    }
    if full != expected_full
        || short_complete + short_incomplete != expected_full - 1
        || histories.len() != inputs.histories.len()
        || observe(graph, &held.bytes, plan, &vec![Available; k + 1]).is_ok()
    {
        return Err(err(
            "original full/prefix coverage or schedule bound differs",
        ));
    }
    held.check()?;
    candidate.bind_linked_image(&held.bytes)?;
    Ok(OwnO0LegacyHeapMapModelReport {
        source,
        tier: graph.tier(),
        reserve_bound: k,
        histories,
        full,
        short_complete,
        short_incomplete,
        normal: normal.ok_or_else(|| err("original normal schedule absent"))?,
        statuses,
        sparse_peak,
        sparse_max_events,
        runtime,
    })
}

/// Explicit finite model-only LegacyMap route. Classifies the original source
/// exactly once, with its original minimum tier and independent proof.
/// Typed maps are rejected; there is no alternate-tier, fixed-fixture or
/// legacy backend retry, nor caller-controlled runtime, path or schedules.
pub fn validate_experimental_own_legacy_heap_map(
    source: &str,
) -> Result<OwnO0LegacyHeapMapModelReport<'_>, OwnO0Error> {
    let classified = classify_source(source).map_err(OwnO0Error::RouteRejected)?;
    let inputs =
        prepare_classified_legacy(source, classified).map_err(OwnO0Error::RouteRejected)?;
    let proof = Proof::Legacy(&inputs.verified);
    let candidate = WideMapObject::build(proof).map_err(OwnO0Error::RouteRejected)?;
    candidate
        .check(proof)
        .map_err(OwnO0Error::BindingRejected)?;
    let runtime = crate::buffer_link::compile_heap_map_runtime_tier(candidate.runtime().tier)
        .map_err(OwnO0Error::BindingRejected)?;
    let held = Retained::link(&candidate, &runtime).map_err(OwnO0Error::BindingRejected)?;
    held.check().map_err(OwnO0Error::BindingRejected)?;
    let correspondence = bind_legacy_map_runtime(&candidate, &runtime, &held.bytes)
        .map_err(OwnO0Error::BindingRejected)?;
    let report = compare_retained(source, &inputs, &candidate, &held, correspondence)
        .map_err(OwnO0Error::ModelRejected)?;
    held.check().map_err(OwnO0Error::BindingRejected)?;
    if bind_legacy_map_runtime(&candidate, &runtime, &held.bytes)
        .map_err(OwnO0Error::BindingRejected)?
        != correspondence
    {
        return Err(OwnO0Error::BindingRejected(err(
            "retained runtime correspondence changed",
        )));
    }
    candidate
        .check(proof)
        .map_err(OwnO0Error::BindingRejected)?;
    candidate
        .validate_fixed_runtime(&runtime)
        .map_err(OwnO0Error::BindingRejected)?;
    held.finish().map_err(OwnO0Error::BindingRejected)?;
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_original_legacy_report_rejects_detached_candidate_and_source_no_launch() {
        let source = include_str!("../../tests/fixtures/public_heap_map_collision.rb");
        let inputs = prepare_classified_legacy(source, classify_source(source).unwrap()).unwrap();
        let other = prepare_classified_legacy(source, classify_source(source).unwrap()).unwrap();
        let candidate = WideMapObject::build(Proof::Legacy(&inputs.verified)).unwrap();
        let runtime =
            crate::buffer_link::compile_heap_map_runtime_tier(candidate.runtime().tier).unwrap();
        let held = Retained::link(&candidate, &runtime).unwrap();
        let correspondence = bind_legacy_map_runtime(&candidate, &runtime, &held.bytes).unwrap();
        let valid = compare_retained(source, &inputs, &candidate, &held, correspondence).unwrap();
        assert_eq!(valid.normal_status(), 37);
        assert!(compare_retained(source, &other, &candidate, &held, correspondence).is_err());
        let detached = format!("{source}\n");
        assert!(compare_retained(&detached, &inputs, &candidate, &held, correspondence).is_err());
        held.finish().unwrap();
    }
}
