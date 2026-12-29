//! Opt-in linked report for the original sealed composed typed Pop/Replace
//! source graph. Exact original typed-tail runtime correspondence and
//! loader-visible STATE are independently checked in the retained image.
//! The compiler-owned Rust runtime remains trusted input. Never returns
//! an image or executable token.
use super::{
    experimental::OwnO0Error,
    experimental_effect::OwnO0EffectObjectRoute,
    reloc_object::TYPED_TRUNCATE_TAIL_NAME,
    typed_mutation_reloc::TypedMutationObject,
    typed_resource_abi::{TypedProfile, TypedResourceAbi},
    typed_vector_retained::{FUEL, Retained},
    typed_vector_runtime_binding::{RuntimeCorrespondence, bind_startup, bind_typed_tail_runtime},
};
use crate::composed_typed_compare::compare_mixed_all;
use object_reader::{
    Object, ObjectSection, ObjectSymbol, SectionKind, SymbolKind, read::elf::ElfFile64,
};
use rable_logic::{PreparedComposedMutationMachineLayout, TypedMutationProfile};
use rable_semantics::{
    ComposedMutationObservation, ResourceFixtureAllocation as A, model_closed_composed_mutation_elf,
};
use std::collections::BTreeSet;

type R<T> = Result<T, String>;
fn err(reason: &str) -> String {
    format!("own O0 generic typed Mutation report: {reason}")
}

/// The independently compared complete observation from the actual retained
/// image, or the exact admitted incomplete-response diagnostic. A prefix
/// requiring another growth response is not a completed execution claim.
#[derive(Clone, Debug)]
pub enum OwnO0TypedMutationOutcome {
    Returned(ComposedMutationObservation),
    Incomplete { consumed: usize, diagnostic: String },
}

#[derive(Clone, Debug)]
pub struct OwnO0TypedMutationHistory {
    schedule: Vec<A>,
    outcome: OwnO0TypedMutationOutcome,
}
impl OwnO0TypedMutationHistory {
    pub fn schedule(&self) -> &[A] {
        &self.schedule
    }

    pub fn outcome(&self) -> &OwnO0TypedMutationOutcome {
        &self.outcome
    }
}

/// Data-only, proof-bound finite-model report. No image, retained object,
/// output path, executable artifact, or native-ready authority. The linked
/// caller, startup and exact compiler-owned typed-tail runtime relocation
/// correspondence/initializer are checked; nonexecuted unwind metadata
/// is not a full CIE/FDE rewrite or Rust compiler correctness proof.
#[derive(Debug)]
pub struct OwnO0TypedMutationModelReport<'p> {
    proof: &'p PreparedComposedMutationMachineLayout<'p>,
    growth_bound: usize,
    histories: Vec<OwnO0TypedMutationHistory>,
    statuses: BTreeSet<u8>,
    runtime: RuntimeCorrespondence,
}
impl OwnO0TypedMutationModelReport<'_> {
    pub fn route(&self) -> OwnO0EffectObjectRoute {
        OwnO0EffectObjectRoute::TypedMutation
    }

    pub fn check_binding(
        &self,
        proof: &PreparedComposedMutationMachineLayout<'_>,
        route: OwnO0EffectObjectRoute,
    ) -> Result<(), OwnO0Error> {
        if !std::ptr::eq(self.proof, proof) || self.route() != route {
            return Err(OwnO0Error::BindingRejected(err(
                "original prepared mutation proof or route differs",
            )));
        }
        Ok(())
    }

    pub fn histories(&self) -> &[OwnO0TypedMutationHistory] {
        &self.histories
    }

    pub fn history_counts(&self) -> (usize, usize) {
        let full = self
            .histories
            .iter()
            .filter(|h| h.schedule.len() == self.growth_bound)
            .count();
        (full, self.histories.len() - full)
    }

    /// Actual measured, mode-specific correspondence counts. Functions,
    /// PC32, absolute32, signed absolute32, STATE bytes, original unwind
    /// references; the report supplies no linked bytes.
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

    pub fn checked_statuses(&self) -> &BTreeSet<u8> {
        &self.statuses
    }
}

fn bind_tail_export(image: &[u8]) -> R<()> {
    // Shared static startup check also checks the baseline eight runtime
    // export identities. Require the exact additional typed-tail export,
    // whether or not a particular admitted mutation graph calls it.
    bind_startup(image)?;
    let file =
        ElfFile64::<object_reader::Endianness>::parse(image).map_err(|why| why.to_string())?;
    let mut found = file
        .symbols()
        .filter(|s| s.name() == Ok(TYPED_TRUNCATE_TAIL_NAME));
    let s = found
        .next()
        .ok_or_else(|| err("linked typed-tail export missing"))?;
    if found.next().is_some()
        || !s.is_definition()
        || !s.is_global()
        || s.is_weak()
        || s.kind() != SymbolKind::Text
        || s.size() == 0
    {
        return Err(err("linked typed-tail export identity differs"));
    }
    let section = file
        .section_by_index(
            s.section_index()
                .ok_or_else(|| err("linked typed-tail section missing"))?,
        )
        .map_err(|why| why.to_string())?;
    if section.kind() != SectionKind::Text
        || section
            .data_range(s.address(), s.size())
            .map_err(|why| why.to_string())?
            .is_none()
    {
        return Err(err("linked typed-tail extent differs"));
    }
    Ok(())
}

/// Explicit finite linked-model route for one original composed mutation
/// proof: transfer/fresh typed owner calls, typed Pop/Replace exits and
/// original independent reference effects. No fixture equality, alternate
/// producer, external runtime/schedules/bytes/path or generated host run.
/// Existing typed mutation preparation bounds and runtime mode are unchanged.
pub fn validate_experimental_own_typed_mutation_model<'p>(
    proof: &'p PreparedComposedMutationMachineLayout<'p>,
    route: OwnO0EffectObjectRoute,
) -> Result<OwnO0TypedMutationModelReport<'p>, OwnO0Error> {
    if route != OwnO0EffectObjectRoute::TypedMutation
        || proof.capacity_limit() != 64
        || proof.max_growth_responses() > 3
    {
        return Err(OwnO0Error::RouteRejected(err(
            "outside original composed typed mutation profile",
        )));
    }
    let abi =
        TypedResourceAbi::new(TypedProfile::Mutation(proof)).map_err(OwnO0Error::RouteRejected)?;
    let candidate = TypedMutationObject::build(&abi).map_err(OwnO0Error::RouteRejected)?;
    candidate.check(&abi).map_err(OwnO0Error::BindingRejected)?;
    // The existing compiler-owned mixed mode has the original tail primitive.
    // Do not substitute the plain Vector runtime; the distinct exact
    // typed-tail correspondence binder requires its measured catalog.
    let runtime =
        crate::typed_mutation_fixture::compile_mutation_runtime(TypedMutationProfile::Mixed)
            .map_err(OwnO0Error::BindingRejected)?;
    candidate
        .validate_fixed_runtime(&runtime)
        .map_err(OwnO0Error::BindingRejected)?;
    let retained =
        Retained::link(candidate.object(), &runtime).map_err(OwnO0Error::BindingRejected)?;
    candidate
        .bind_linked_image(&retained.bytes)
        .map_err(OwnO0Error::BindingRejected)?;
    bind_tail_export(&retained.bytes).map_err(OwnO0Error::BindingRejected)?;
    let runtime_facts =
        bind_typed_tail_runtime(&runtime, &retained.bytes).map_err(OwnO0Error::BindingRejected)?;
    let mut observations = vec![];
    let facts = compare_mixed_all(proof, candidate.descriptor(), |schedule| {
        retained.check()?;
        let actual = model_closed_composed_mutation_elf(
            &retained.bytes,
            FUEL,
            candidate.descriptor(),
            schedule,
        );
        retained.check()?;
        observations.push((schedule.to_vec(), actual.clone()));
        actual
    })
    .map_err(OwnO0Error::ModelRejected)?;
    retained.check().map_err(OwnO0Error::BindingRejected)?;
    candidate
        .bind_linked_image(&retained.bytes)
        .map_err(OwnO0Error::BindingRejected)?;
    bind_tail_export(&retained.bytes).map_err(OwnO0Error::BindingRejected)?;

    if bind_typed_tail_runtime(&runtime, &retained.bytes).map_err(OwnO0Error::BindingRejected)?
        != runtime_facts
    {
        return Err(OwnO0Error::BindingRejected(err(
            "typed-tail runtime correspondence changed",
        )));
    }
    let growth_bound = proof.max_growth_responses();
    let mut histories = Vec::<OwnO0TypedMutationHistory>::new();
    for (schedule, actual) in observations {
        if schedule.len() > growth_bound || histories.iter().any(|h| h.schedule == schedule) {
            return Err(OwnO0Error::ModelRejected(err(
                "duplicate or oversized history",
            )));
        }
        // Only reached when compare_mixed_all has independently matched
        // source, byte graph, exact proof and decoded mutation boundaries,
        // including the exact exhausted-response diagnostic for prefixes.
        let outcome = match actual {
            Ok(observed) => OwnO0TypedMutationOutcome::Returned(observed),
            Err(diagnostic) if schedule.len() < growth_bound => {
                OwnO0TypedMutationOutcome::Incomplete {
                    consumed: schedule.len(),
                    diagnostic,
                }
            }
            Err(_) => return Err(OwnO0Error::ModelRejected(err("nonordinary full history"))),
        };
        histories.push(OwnO0TypedMutationHistory { schedule, outcome });
    }
    let statuses = facts.iter().map(|f| f.status).collect::<BTreeSet<_>>();
    let actual_statuses = histories
        .iter()
        .filter_map(|h| match &h.outcome {
            OwnO0TypedMutationOutcome::Returned(a) => Some(a.ordinary.elf.exit),
            OwnO0TypedMutationOutcome::Incomplete { .. } => None,
        })
        .collect::<BTreeSet<_>>();
    let report = OwnO0TypedMutationModelReport {
        proof,
        growth_bound,
        histories,
        statuses,
        runtime: runtime_facts,
    };
    if report.history_counts() != (1usize << growth_bound, (1usize << growth_bound) - 1)
        || facts.len() != 1usize << growth_bound
        || report.statuses != actual_statuses
    {
        return Err(OwnO0Error::ModelRejected(err(
            "exact history inventory differs",
        )));
    }
    report.check_binding(proof, route)?;
    Ok(report)
}
