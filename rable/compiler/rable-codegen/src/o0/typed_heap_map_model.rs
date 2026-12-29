//! Explicit original-proof typed HeapMap8 finite linked-model report.
//! Actual caller, startup, tier/mode and each complete or incomplete
//! observation are checked on one private retained image. The measured
//! compiler-owned Map runtime text/relocation, STATE initializer and loader
//! mapping correspondence are checked before and after the histories. No
//! immutable image, NativeReady, publication path or fallback is exposed.
use super::{
    experimental::OwnO0Error,
    experimental_heap::OwnO0HeapObjectRoute,
    typed_heap_map_runtime_binding::{RuntimeCorrespondence, bind_typed_map_runtime},
    wide_map_abi::Proof,
    wide_map_reloc::WideMapObject,
    wide_map_validate::Retained,
};
use crate::typed_map_compare::{FUEL, compare_decoded, compare_plan};
use rable_logic::heap_map_proof::{self, VerifiedTypedHeapMap};
use rable_mir::heap_map_graph::{self as graph, HeapMapTier};
use rable_semantics::{
    HeapMapModelRun, HeapMapTier as ModelTier, ResourceFixtureAllocation as A,
    model_closed_heap_map_elf_tier_checked,
    resource_reference::ReserveResponse::{self, Available, Denied},
};
use std::collections::BTreeSet;

type R<T> = Result<T, String>;
fn err(reason: &str) -> String {
    format!("own O0 typed HeapMap8 report: {reason}")
}

/// The exact supplied model allocation schedule and independently compared
/// actual decoded observation. A missing response is a typed incomplete
/// prefix (source site, requested extent and unchanged owner/mapping state),
/// never a fabricated successful execution.
#[derive(Clone, Debug)]
pub struct OwnO0TypedHeapMapHistory {
    schedule: Vec<ReserveResponse>,
    outcome: HeapMapModelRun,
}
impl OwnO0TypedHeapMapHistory {
    pub fn schedule(&self) -> &[ReserveResponse] {
        &self.schedule
    }
    pub fn outcome(&self) -> &HeapMapModelRun {
        &self.outcome
    }
}

/// Data-only, borrowed original proof-bound finite model report. The
/// compiler-owned Slots8 runtime is trusted input. Its exact measured
/// text/relocation, full initializer and loader mapping correspondence
/// and actual finite histories are checked; this is not an independent Rust
/// compiler correctness or unwind CIE/FDE rewriting proof. This type
/// provides no executable bytes or path.
#[derive(Debug)]
pub struct OwnO0TypedHeapMapModelReport<'p> {
    proof: &'p VerifiedTypedHeapMap,
    reserve_bound: usize,
    histories: Vec<OwnO0TypedHeapMapHistory>,
    full: usize,
    short_complete: usize,
    short_incomplete: usize,
    normal: u8,
    statuses: BTreeSet<u8>,
    runtime: RuntimeCorrespondence,
}
impl OwnO0TypedHeapMapModelReport<'_> {
    pub fn route(&self) -> OwnO0HeapObjectRoute {
        OwnO0HeapObjectRoute::TypedMap
    }

    pub fn check_binding(
        &self,
        proof: &VerifiedTypedHeapMap,
        route: OwnO0HeapObjectRoute,
    ) -> Result<(), OwnO0Error> {
        if !std::ptr::eq(self.proof, proof) || route != self.route() {
            return Err(OwnO0Error::BindingRejected(err(
                "retained original typed Map proof or route differs",
            )));
        }
        Ok(())
    }

    pub fn tier(&self) -> HeapMapTier {
        HeapMapTier::Slots8
    }

    pub fn reserve_bound(&self) -> usize {
        self.reserve_bound
    }

    pub fn histories(&self) -> &[OwnO0TypedHeapMapHistory] {
        &self.histories
    }

    /// All full schedules, completed shorter schedules (unused responses
    /// are permitted only as in the original proof), and exact incomplete
    /// shorter schedules, respectively.
    pub fn history_counts(&self) -> (usize, usize, usize) {
        (self.full, self.short_complete, self.short_incomplete)
    }

    pub fn normal_status(&self) -> u8 {
        self.normal
    }

    pub fn checked_statuses(&self) -> &BTreeSet<u8> {
        &self.statuses
    }

    /// Measured Map8 function count, PC32 text fields, ABS32 text fields,
    /// STATE bytes and original unwind relocation count. These are exact
    /// linked-runtime correspondence facts, not executable authority.
    pub fn runtime_correspondence_counts(&self) -> (usize, usize, usize, u64, usize) {
        let r = self.runtime;
        (
            r.functions,
            r.relative,
            r.absolute,
            r.state_bytes,
            r.unwind_relocations,
        )
    }
}

fn schedules(k: usize) -> impl Iterator<Item = Vec<ReserveResponse>> {
    (0..=k).flat_map(move |len| {
        (0..(1usize << len)).map(move |mask| {
            (0..len)
                .map(|bit| {
                    if mask & (1 << bit) == 0 {
                        Available
                    } else {
                        Denied
                    }
                })
                .collect()
        })
    })
}

fn observe<'p>(
    candidate: &WideMapObject<'_>,
    retained: &Retained,
    proof: &'p VerifiedTypedHeapMap,
    runtime: RuntimeCorrespondence,
) -> R<OwnO0TypedHeapMapModelReport<'p>> {
    let graph = proof.graph();
    if !matches!(candidate.proof(), Proof::Typed(p) if std::ptr::eq(p, proof)) {
        return Err(err("original typed Map caller proof differs"));
    }
    let plan = candidate.bind_linked_image(&retained.bytes)?;
    compare_plan(graph, plan)?;
    // Different map tiers must not be accepted by the machine observer
    // even if the caller itself could run with the wrong capacity horizon.
    for wrong in [
        ModelTier::Slots16,
        ModelTier::Slots64,
        ModelTier::Slots256,
        ModelTier::Slots4096,
    ] {
        if !matches!(
            model_closed_heap_map_elf_tier_checked(&retained.bytes, FUEL, plan, &[], wrong),
            Err(e) if e.contains("tier marker")
        ) {
            return Err(err("wrong linked Map tier marker accepted"));
        }
    }

    let k = graph.positive_reserve_sites();
    let mut full = 0;
    let mut short_complete = 0;
    let mut short_incomplete = 0;
    let mut normal = None;
    let mut statuses = BTreeSet::new();
    let mut histories = vec![];
    for responses in schedules(k) {
        // Exactly one original source history paired with its independent
        // typed reference, not a row guessed from the caller or emitter.
        let mut matching = proof
            .histories()
            .iter()
            .zip(proof.references())
            .filter(|(h, _)| h.responses == responses);
        let (h, reference) = matching
            .next()
            .ok_or_else(|| err("original typed history absent"))?;
        if matching.next().is_some() {
            return Err(err("duplicate original typed history"));
        }
        retained.check()?;
        let schedule = responses
            .iter()
            .map(|r| match r {
                Available => A::Available,
                Denied => A::Denied,
            })
            .collect::<Vec<_>>();
        let actual = model_closed_heap_map_elf_tier_checked(
            &retained.bytes,
            FUEL,
            plan,
            &schedule,
            ModelTier::Slots8,
        )?;
        compare_decoded(graph, plan, h, reference, &actual)?;
        match &actual {
            HeapMapModelRun::Complete(o) => {
                if o.elf.instructions > FUEL {
                    return Err(err("original model fuel bound exceeded"));
                }
                statuses.insert(o.elf.exit);
                if responses.len() == k {
                    full += 1;
                    if responses.iter().all(|&r| r == Available)
                        && normal.replace(o.elf.exit).is_some()
                    {
                        return Err(err("duplicate full available history"));
                    }
                } else {
                    short_complete += 1;
                }
            }
            HeapMapModelRun::MissingResponse(_) => {
                if responses.len() == k {
                    return Err(err("original full history lacks response"));
                }
                short_incomplete += 1;
            }
        }
        retained.check()?;
        histories.push(OwnO0TypedHeapMapHistory {
            schedule: responses,
            outcome: actual,
        });
    }
    let expected_full = 1usize << k;
    if full != expected_full
        || short_complete + short_incomplete != expected_full - 1
        || histories.len() != proof.histories().len()
        || histories.len() != proof.references().len()
    {
        return Err(err(
            "exact original full and short history coverage differs",
        ));
    }
    Ok(OwnO0TypedHeapMapModelReport {
        proof,
        reserve_bound: k,
        histories,
        full,
        short_complete,
        short_incomplete,
        normal: normal.ok_or_else(|| err("original full available history missing"))?,
        statuses,
        runtime,
    })
}

/// Explicit finite linked-model route for the original sealed typed Map8
/// graph. Source operation, table capacity, owner and response budgets are
/// the existing profile. No fixed source equality, allocation override,
/// external runtime/bytes/path, or hidden legacy/Set/larger-tier fallback.
pub fn validate_experimental_own_typed_heap_map(
    proof: &VerifiedTypedHeapMap,
    route: OwnO0HeapObjectRoute,
) -> Result<OwnO0TypedHeapMapModelReport<'_>, OwnO0Error> {
    let graph = proof.graph();
    let k = graph.positive_reserve_sites();
    if route != OwnO0HeapObjectRoute::TypedMap
        || graph.tier() != HeapMapTier::Slots8
        || k > graph::MAX_POSITIVE_RESERVE_SITES
        || graph.sites().len() > graph::MAX_OPERATIONS
        || proof.histories().len() != (1usize << (k + 1)) - 1
        || proof.references().len() != proof.histories().len()
    {
        return Err(OwnO0Error::RouteRejected(err(
            "outside original typed Map8 proof profile",
        )));
    }
    // The sealed proof is checked against its own source-derived independent
    // history/reference preparation, not against a selected literal fixture.
    let fresh = heap_map_proof::verify_typed(graph.source())
        .map_err(|why| OwnO0Error::RouteRejected(format!("original typed Map proof: {why:?}")))?;
    if fresh.graph() != graph
        || fresh.histories() != proof.histories()
        || fresh.references() != proof.references()
    {
        return Err(OwnO0Error::RouteRejected(err(
            "original typed Map proof/reference differs",
        )));
    }
    let candidate = WideMapObject::build(Proof::Typed(proof)).map_err(OwnO0Error::RouteRejected)?;
    if candidate.runtime().tier != crate::buffer_link::HeapMapRuntimeTier::Slots8
        || candidate.runtime().marker.is_some()
    {
        return Err(OwnO0Error::RouteRejected(err(
            "retained typed Map runtime mode differs",
        )));
    }
    candidate
        .check(Proof::Typed(proof))
        .map_err(OwnO0Error::BindingRejected)?;
    let runtime = crate::buffer_link::compile_heap_map_runtime_tier(candidate.runtime().tier)
        .map_err(OwnO0Error::BindingRejected)?;
    let retained = Retained::link(&candidate, &runtime).map_err(OwnO0Error::BindingRejected)?;
    let runtime_facts =
        bind_typed_map_runtime(&runtime, &retained.bytes).map_err(OwnO0Error::BindingRejected)?;
    let report =
        observe(&candidate, &retained, proof, runtime_facts).map_err(OwnO0Error::ModelRejected)?;
    candidate
        .bind_linked_image(&retained.bytes)
        .map_err(OwnO0Error::BindingRejected)?;
    if bind_typed_map_runtime(&runtime, &retained.bytes).map_err(OwnO0Error::BindingRejected)?
        != runtime_facts
    {
        return Err(OwnO0Error::BindingRejected(err(
            "retained Map8 runtime correspondence changed",
        )));
    }
    retained.finish().map_err(OwnO0Error::BindingRejected)?;
    report.check_binding(proof, route)?;
    Ok(report)
}
