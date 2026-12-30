//! Explicit original-proof typed HeapSet8 finite linked-model report.
//! Exact independent Set source/catalog and actual decoded operation histories
//! on one retained non-executable image. Measured Set runtime text, fields,
//! exact STATE and distinct marker initializers and loader mapping are bound
//! before and after the histories. No Map conversion, arbitrary collection,
//! immutable artifact, native/host or path.
use super::{
    asm::heap_associative::ObserverPlan,
    experimental::OwnO0Error,
    experimental_heap::OwnO0HeapObjectRoute,
    heap_associative_lower::SourceProof,
    heap_associative_reloc::HeapAssociativeObject,
    heap_associative_validate::Retained,
    typed_heap_set_runtime_binding::{RuntimeCorrespondence, bind_typed_set_runtime},
};
use rable_logic::heap_map_proof::{self, SetCompletion, VerifiedHeapSet};
use rable_mir::heap_map_graph::{self as graph, HeapMapTier};
use rable_semantics::{
    HeapMapEvent, HeapMapMode, HeapMapModelRun, HeapMapOperation, HeapMapTier as ModelTier,
    ResourceFixtureAllocation as A,
    heap_set_comparison::{compare_set_catalog, compare_set_machine},
    model_closed_heap_map_elf_tier_checked, model_closed_heap_set_elf_checked,
    resource_reference::ReserveResponse::{self, Available, Denied},
};
use std::collections::BTreeSet;

const FUEL: u64 = 1_000_000;
type R<T> = Result<T, String>;
fn err(reason: &str) -> String {
    format!("own O0 typed HeapSet8 report: {reason}")
}

/// The exact supplied finite allocation schedule and independently compared
/// actual Set-mode decoded observation. Missing response is precise prefix
/// evidence rather than a fabricated complete execution.
#[derive(Clone, Debug)]
pub struct OwnO0TypedHeapSetHistory {
    schedule: Vec<ReserveResponse>,
    outcome: HeapMapModelRun,
}
impl OwnO0TypedHeapSetHistory {
    pub fn schedule(&self) -> &[ReserveResponse] {
        &self.schedule
    }
    pub fn outcome(&self) -> &HeapMapModelRun {
        &self.outcome
    }
}

/// Data-only, proof-bound finite Set model report. The compiler-owned Set
/// runtime is trusted input: measured Set text/relocation, STATE and mode
/// marker initializers, loader mapping and all original source histories
/// are independently checked. No Map runtime facts substitute for Set.
/// This is not a Rust-correctness or linked CIE/FDE rewriting proof.
/// This type carries no executable bytes/path.
#[derive(Debug)]
pub struct OwnO0TypedHeapSetModelReport<'p> {
    proof: &'p VerifiedHeapSet,
    reserve_bound: usize,
    histories: Vec<OwnO0TypedHeapSetHistory>,
    full: usize,
    short_complete: usize,
    short_incomplete: usize,
    duplicates_read_only: usize,
    normal: u8,
    statuses: BTreeSet<u8>,
    runtime: RuntimeCorrespondence,
}
impl OwnO0TypedHeapSetModelReport<'_> {
    pub fn route(&self) -> OwnO0HeapObjectRoute {
        OwnO0HeapObjectRoute::TypedSet
    }
    pub fn check_binding(
        &self,
        proof: &VerifiedHeapSet,
        route: OwnO0HeapObjectRoute,
    ) -> Result<(), OwnO0Error> {
        if !std::ptr::eq(self.proof, proof) || route != self.route() {
            return Err(OwnO0Error::BindingRejected(err(
                "retained original Set proof or route differs",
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
    pub fn histories(&self) -> &[OwnO0TypedHeapSetHistory] {
        &self.histories
    }
    /// Full schedules, completed shorter schedules, incomplete shorter schedules.
    pub fn history_counts(&self) -> (usize, usize, usize) {
        (self.full, self.short_complete, self.short_incomplete)
    }
    /// Actual completed duplicated insert operations across all modeled rows,
    /// including the completed prefix of an incomplete allocation schedule.
    /// Each one reads storage but performs no table/descriptor/owner writes.
    pub fn read_only_duplicate_visits(&self) -> usize {
        self.duplicates_read_only
    }
    pub fn normal_status(&self) -> u8 {
        self.normal
    }
    pub fn checked_statuses(&self) -> &BTreeSet<u8> {
        &self.statuses
    }
    /// Independently measured Set8 functions, PC32 text fields, ABS32 text
    /// fields, STATE bytes, distinct read-only marker bytes, and original
    /// unwind relocation count. These facts do not authorize execution.
    pub fn runtime_correspondence_counts(&self) -> (usize, usize, usize, u64, u64, usize) {
        let r = self.runtime;
        (
            r.functions,
            r.relative,
            r.absolute,
            r.state_bytes,
            r.marker_bytes,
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

fn read_only_duplicates(run: &HeapMapModelRun) -> R<usize> {
    let (mode, tier, operations) = match run {
        HeapMapModelRun::Complete(o) => (o.mode, o.tier, &o.operations),
        HeapMapModelRun::MissingResponse(o) => (o.mode, o.tier, &o.operations),
    };
    if mode != HeapMapMode::Set || tier != ModelTier::Slots8 {
        return Err(err("actual decoded operation mode/tier differs"));
    }
    let mut duplicates = 0;
    for o in operations {
        if o.kind == HeapMapOperation::SetInsert && o.result[0] == 1 {
            if o.result != [1, 0]
                || o.events.is_empty()
                || !o
                    .events
                    .iter()
                    .all(|e| matches!(e, HeapMapEvent::Access { write: false, .. }))
                || !o.descriptor_writes.is_empty()
                || o.before != o.after
                || o.table_before != o.table_after
                || o.owners_before != o.owners_after
            {
                return Err(err(
                    "duplicate Set insertion changed state or performed a write",
                ));
            }
            duplicates += 1;
        }
    }
    Ok(duplicates)
}

/// Explicit finite linked-model route for one sealed original typed Set8
/// graph. Source operation, key kinds, owner, response and capacity budgets
/// are exactly the existing profile. No fixed source equality, allocation
/// override, external runtime/bytes/path or hidden Map/legacy/other fallback.
pub fn validate_experimental_own_typed_heap_set(
    proof: &VerifiedHeapSet,
    route: OwnO0HeapObjectRoute,
) -> Result<OwnO0TypedHeapSetModelReport<'_>, OwnO0Error> {
    let graph = proof.graph();
    let k = graph.positive_reserve_sites();
    if route != OwnO0HeapObjectRoute::TypedSet
        || graph.tier() != HeapMapTier::Slots8
        || k > graph::MAX_POSITIVE_RESERVE_SITES
        || graph.sites().len() > graph::MAX_OPERATIONS
        || proof.histories().len() != (1usize << (k + 1)) - 1
        || proof.references().len() != proof.histories().len()
    {
        return Err(OwnO0Error::RouteRejected(err(
            "outside original typed Set8 proof profile",
        )));
    }
    let fresh = heap_map_proof::verify_set(graph.source())
        .map_err(|why| OwnO0Error::RouteRejected(format!("original Set proof: {why:?}")))?;
    if fresh.graph() != graph
        || fresh.histories() != proof.histories()
        || fresh.references() != proof.references()
    {
        return Err(OwnO0Error::RouteRejected(err(
            "original Set proof/reference differs",
        )));
    }
    let candidate =
        HeapAssociativeObject::build(SourceProof::Set(proof)).map_err(OwnO0Error::RouteRejected)?;
    candidate
        .check(SourceProof::Set(proof))
        .map_err(OwnO0Error::BindingRejected)?;
    if !matches!(candidate.proof(),SourceProof::Set(p) if std::ptr::eq(p,proof)) {
        return Err(OwnO0Error::BindingRejected(err(
            "original Set caller/proof differs",
        )));
    }
    let runtime =
        crate::buffer_link::compile_heap_set_runtime().map_err(OwnO0Error::BindingRejected)?;
    let retained = Retained::link(&candidate, &runtime).map_err(OwnO0Error::BindingRejected)?;
    retained.check().map_err(OwnO0Error::BindingRejected)?;
    let bound_runtime =
        bind_typed_set_runtime(&runtime, &retained.bytes).map_err(OwnO0Error::BindingRejected)?;
    // The precise original caller/actual E8 targets and distinct linked
    // Set runtime marker are independently bound, before source histories.
    let ObserverPlan::Set(plan) = candidate
        .bind_linked_image(&retained.bytes)
        .map_err(OwnO0Error::BindingRejected)?
    else {
        return Err(OwnO0Error::BindingRejected(err(
            "linked original Set descriptor mode differs",
        )));
    };
    compare_set_catalog(graph, plan)
        .map_err(|why| OwnO0Error::BindingRejected(format!("Set source/catalog: {why:?}")))?;
    for tier in [
        ModelTier::Slots8,
        ModelTier::Slots16,
        ModelTier::Slots64,
        ModelTier::Slots256,
        ModelTier::Slots4096,
    ] {
        if model_closed_heap_map_elf_tier_checked(&retained.bytes, FUEL, &plan.plan, &[], tier)
            .is_ok()
        {
            return Err(OwnO0Error::ModelRejected(err(
                "Set image acquired Map authority",
            )));
        }
    }

    let mut full = 0;
    let mut short_complete = 0;
    let mut short_incomplete = 0;
    let mut duplicates_read_only = 0;
    let mut normal = None;
    let mut statuses = BTreeSet::new();
    let mut histories = vec![];
    for responses in schedules(k) {
        let mut matching = proof
            .histories()
            .iter()
            .zip(proof.references())
            .filter(|(h, _)| h.responses == responses);
        let (h, reference) = matching
            .next()
            .ok_or_else(|| OwnO0Error::ModelRejected(err("original Set history absent")))?;
        if matching.next().is_some() {
            return Err(OwnO0Error::ModelRejected(err(
                "duplicate original Set history",
            )));
        }
        let returned = match h.completion {
            SetCompletion::Returned(ret) => Some(ret),
            SetCompletion::MissingResponse { .. } => None,
        };
        let choices = responses
            .iter()
            .map(|r| match r {
                Available => A::Available,
                Denied => A::Denied,
            })
            .collect::<Vec<_>>();
        retained.check().map_err(OwnO0Error::BindingRejected)?;
        let actual = model_closed_heap_set_elf_checked(&retained.bytes, FUEL, plan, &choices)
            .map_err(OwnO0Error::ModelRejected)?;
        compare_set_machine(graph, &responses, reference, returned, plan, &actual).map_err(
            |why| {
                OwnO0Error::ModelRejected(format!("original Set exact machine/reference: {why:?}"))
            },
        )?;
        duplicates_read_only += read_only_duplicates(&actual).map_err(OwnO0Error::ModelRejected)?;
        match &actual {
            HeapMapModelRun::Complete(o) => {
                if o.elf.instructions > FUEL {
                    return Err(OwnO0Error::ModelRejected(err(
                        "original Set model fuel bound exceeded",
                    )));
                }
                statuses.insert(o.elf.exit);
                if responses.len() == k {
                    full += 1;
                    if responses.iter().all(|&r| r == Available)
                        && normal.replace(o.elf.exit).is_some()
                    {
                        return Err(OwnO0Error::ModelRejected(err(
                            "duplicate full available Set history",
                        )));
                    }
                } else {
                    short_complete += 1;
                }
            }
            HeapMapModelRun::MissingResponse(_) => {
                if responses.len() == k {
                    return Err(OwnO0Error::ModelRejected(err(
                        "original full Set history lacks response",
                    )));
                }
                short_incomplete += 1;
            }
        }
        retained.check().map_err(OwnO0Error::BindingRejected)?;
        histories.push(OwnO0TypedHeapSetHistory {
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
        return Err(OwnO0Error::ModelRejected(err(
            "exact original Set full/short history coverage differs",
        )));
    }
    if !matches!(candidate.bind_linked_image(&retained.bytes).map_err(OwnO0Error::BindingRejected)?, ObserverPlan::Set(rebound) if rebound==plan)
    {
        return Err(OwnO0Error::BindingRejected(err(
            "retained Set descriptor changed",
        )));
    }
    retained.check().map_err(OwnO0Error::BindingRejected)?;
    if bind_typed_set_runtime(&runtime, &retained.bytes).map_err(OwnO0Error::BindingRejected)?
        != bound_runtime
    {
        return Err(OwnO0Error::BindingRejected(err(
            "retained exact Set runtime correspondence changed",
        )));
    }
    retained.finish().map_err(OwnO0Error::BindingRejected)?;
    let report = OwnO0TypedHeapSetModelReport {
        proof,
        reserve_bound: k,
        histories,
        full,
        short_complete,
        short_incomplete,
        duplicates_read_only,
        normal: normal
            .ok_or_else(|| OwnO0Error::ModelRejected(err("full available Set history missing")))?,
        statuses,
        runtime: bound_runtime,
    };
    report.check_binding(proof, route)?;
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_semantics::HeapSetKeyKind;

    #[test]
    fn original_typed_set_model_rejects_duplicate_write_nominal_key_and_missing_extent_no_launch() {
        let src = include_str!("../../tests/fixtures/public_heap_set_status.rb")
            .replace("HashSet<u8>", "HashSet<i16>")
            .replace("cast::<u8>(255)", "cast::<i16>(-32768)");
        let p = heap_map_proof::verify_set(&src).unwrap();
        let report =
            validate_experimental_own_typed_heap_set(&p, OwnO0HeapObjectRoute::TypedSet).unwrap();
        let candidate = HeapAssociativeObject::build(SourceProof::Set(&p)).unwrap();
        let ObserverPlan::Set(plan) = candidate.observer() else {
            panic!("Set plan expected")
        };
        let row = report
            .histories()
            .iter()
            .find(|r| r.schedule() == [Available])
            .unwrap();
        let source = p
            .histories()
            .iter()
            .zip(p.references())
            .find(|(h, _)| h.responses == row.schedule())
            .unwrap();
        let expected_return = match source.0.completion {
            SetCompletion::Returned(ret) => Some(ret),
            _ => panic!("expected short completion"),
        };
        let HeapMapModelRun::Complete(o) = row.outcome() else {
            panic!("expected actual short complete")
        };
        let mut wrong = o.clone();
        let duplicate = wrong
            .operations
            .iter_mut()
            .find(|step| step.kind == HeapMapOperation::SetInsert && step.result == [1, 0])
            .unwrap();
        let Some(HeapMapEvent::Access { write, .. }) = duplicate.events.first_mut() else {
            panic!("duplicate actual read absent")
        };
        *write = true;
        let wrong = HeapMapModelRun::Complete(wrong);
        assert!(read_only_duplicates(&wrong).is_err());
        assert!(
            compare_set_machine(
                p.graph(),
                row.schedule(),
                source.1,
                expected_return,
                plan,
                &wrong
            )
            .is_err()
        );
        let mut wrong = o.clone();
        wrong.mode = HeapMapMode::Map;
        assert!(
            compare_set_machine(
                p.graph(),
                row.schedule(),
                source.1,
                expected_return,
                plan,
                &HeapMapModelRun::Complete(wrong)
            )
            .is_err()
        );

        let mut wrong_plan = plan.clone();
        wrong_plan.owner_keys[0] = HeapSetKeyKind::U8;
        assert!(compare_set_catalog(p.graph(), &wrong_plan).is_err());
        let missing = report
            .histories()
            .iter()
            .find(|r| r.schedule() == [Denied])
            .unwrap();
        let source = p
            .histories()
            .iter()
            .zip(p.references())
            .find(|(h, _)| h.responses == missing.schedule())
            .unwrap();
        let HeapMapModelRun::MissingResponse(o) = missing.outcome() else {
            panic!("expected precise missing Set row")
        };
        let mut wrong = o.clone();
        wrong.requested_bytes += 24;
        assert!(
            compare_set_machine(
                p.graph(),
                missing.schedule(),
                source.1,
                None,
                plan,
                &HeapMapModelRun::MissingResponse(wrong)
            )
            .is_err()
        );
    }
}
