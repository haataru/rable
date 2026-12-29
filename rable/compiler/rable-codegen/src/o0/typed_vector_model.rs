//! Opt-in linked typed-Vector report, bounded by the original prepared graph.
//! Exact caller/entry, the original fixed runtime relocation correspondence,
//! and all modeled effects are checked. The compiler-owned Rust runtime
//! remains trusted input; this data-only report is not executable admission.
use super::{
    experimental::OwnO0Error,
    experimental_effect::OwnO0EffectObjectRoute,
    typed_resource_abi::{TypedProfile, TypedResourceAbi},
    typed_vector_reloc::TypedVectorObject,
    typed_vector_retained::Retained,
    typed_vector_runtime_binding::{RuntimeCorrespondence, bind_fixed_runtime, bind_startup},
};
use crate::composed_typed_compare as compare;
use rable_logic::PreparedComposedTypedMachineLayout;
use rable_semantics::{ComposedTypedObservation, ResourceFixtureAllocation as A};
use std::collections::BTreeSet;

type R<T> = Result<T, String>;
fn err(reason: &str) -> String {
    format!("own O0 generic typed Vector report: {reason}")
}

/// The complete, independently compared actual model observation, or the
/// exact existing incomplete-response classification. Incomplete histories
/// do not claim a completed state or a per-allocation-site runtime certificate.
#[derive(Clone, Debug)]
pub enum OwnO0TypedVectorOutcome {
    Returned(ComposedTypedObservation),
    Incomplete { consumed: usize, diagnostic: String },
}

#[derive(Clone, Debug)]
pub struct OwnO0TypedVectorHistory {
    schedule: Vec<A>,
    outcome: OwnO0TypedVectorOutcome,
}
impl OwnO0TypedVectorHistory {
    pub fn schedule(&self) -> &[A] {
        &self.schedule
    }
    pub fn outcome(&self) -> &OwnO0TypedVectorOutcome {
        &self.outcome
    }
}

/// Data-only report of one original sealed proof on one privately linked
/// image. The report deliberately retains no image/object bytes, output path,
/// file handle, or executable token. The runtime object-to-image binder
/// checks the original retained compiler output and STATE initializer; it
/// does not prove that the external Rust compiler itself is correct.
#[derive(Debug)]
pub struct OwnO0TypedVectorModelReport<'p> {
    proof: &'p PreparedComposedTypedMachineLayout<'p>,
    growth_bound: usize,
    histories: Vec<OwnO0TypedVectorHistory>,
    statuses: BTreeSet<u8>,
    runtime: RuntimeCorrespondence,
}
impl OwnO0TypedVectorModelReport<'_> {
    pub fn route(&self) -> OwnO0EffectObjectRoute {
        OwnO0EffectObjectRoute::TypedVector
    }

    /// Checks the original borrowed proof identity, not just equality of
    /// observations or structural source text.
    pub fn check_binding(
        &self,
        proof: &PreparedComposedTypedMachineLayout<'_>,
        route: OwnO0EffectObjectRoute,
    ) -> Result<(), OwnO0Error> {
        if !std::ptr::eq(self.proof, proof) || route != self.route() {
            return Err(OwnO0Error::BindingRejected(err(
                "original prepared proof or route differs",
            )));
        }
        Ok(())
    }

    pub fn histories(&self) -> &[OwnO0TypedVectorHistory] {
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

    /// Counts from the exact original fixed runtime object-to-image check.
    /// Order: functions, PC32, absolute32, signed absolute32, STATE bytes,
    /// original read-only unwind metadata references. No image is returned.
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

    /// Every returned status comes from the exact complete proof relation.
    pub fn checked_statuses(&self) -> &BTreeSet<u8> {
        &self.statuses
    }
}

/// Verify the finite exact original typed Vector graph using an own ET_REL
/// caller and the existing fixed runtime. No fixture whitelist, user-supplied
/// schedules/bytes/path, old caller fallback, or generated process launch.
/// Uses private temporary linker output solely for bounded machine modeling.
/// No native-ready artifact leaves this function.
pub fn validate_experimental_own_typed_vector_model<'p>(
    proof: &'p PreparedComposedTypedMachineLayout<'p>,
    route: OwnO0EffectObjectRoute,
) -> Result<OwnO0TypedVectorModelReport<'p>, OwnO0Error> {
    if route != OwnO0EffectObjectRoute::TypedVector
        || proof.capacity_limit() != 64
        || proof.max_growth_responses() > 3
    {
        return Err(OwnO0Error::RouteRejected(err(
            "outside original Vector profile",
        )));
    }
    let abi =
        TypedResourceAbi::new(TypedProfile::Vector(proof)).map_err(OwnO0Error::RouteRejected)?;
    let candidate = TypedVectorObject::build(&abi).map_err(OwnO0Error::RouteRejected)?;
    candidate.check(&abi).map_err(OwnO0Error::BindingRejected)?;
    let runtime = crate::buffer_link::compile_buffer_runtime(false, false)
        .map_err(OwnO0Error::BindingRejected)?;
    candidate
        .validate_fixed_runtime(&runtime)
        .map_err(OwnO0Error::BindingRejected)?;
    let retained =
        Retained::link(candidate.object(), &runtime).map_err(OwnO0Error::BindingRejected)?;
    candidate
        .bind_linked_image(&retained.bytes)
        .map_err(OwnO0Error::BindingRejected)?;
    bind_startup(&retained.bytes).map_err(OwnO0Error::BindingRejected)?;
    let runtime_facts =
        bind_fixed_runtime(&runtime, &retained.bytes).map_err(OwnO0Error::BindingRejected)?;
    let mut observations = vec![];
    let facts = compare::compare_all(proof, candidate.descriptor(), |schedule| {
        let actual = retained.observe(candidate.descriptor(), schedule);
        observations.push((schedule.to_vec(), actual.clone()));
        actual
    })
    .map_err(|why| OwnO0Error::ModelRejected(why.to_string()))?;
    retained.check().map_err(OwnO0Error::BindingRejected)?;
    candidate
        .bind_linked_image(&retained.bytes)
        .map_err(OwnO0Error::BindingRejected)?;
    bind_startup(&retained.bytes).map_err(OwnO0Error::BindingRejected)?;

    if bind_fixed_runtime(&runtime, &retained.bytes).map_err(OwnO0Error::BindingRejected)?
        != runtime_facts
    {
        return Err(OwnO0Error::BindingRejected(err(
            "runtime correspondence changed",
        )));
    }
    let growth_bound = proof.max_growth_responses();
    let mut histories = Vec::<OwnO0TypedVectorHistory>::new();
    for (schedule, actual) in observations {
        if schedule.len() > growth_bound || histories.iter().any(|h| h.schedule == schedule) {
            return Err(OwnO0Error::ModelRejected(err(
                "duplicate or oversized history",
            )));
        }
        // Only reached after compare_all admitted all exact source/byte
        // completions and negative incomplete diagnostics. Never generalise
        // arbitrary decoder errors into a report.
        let outcome = match actual {
            Ok(observed) => OwnO0TypedVectorOutcome::Returned(observed),
            Err(diagnostic) if schedule.len() < growth_bound => {
                OwnO0TypedVectorOutcome::Incomplete {
                    consumed: schedule.len(),
                    diagnostic,
                }
            }
            Err(_) => {
                return Err(OwnO0Error::ModelRejected(err("nonordinary full history")));
            }
        };
        histories.push(OwnO0TypedVectorHistory { schedule, outcome });
    }
    let statuses = facts.iter().map(|f| f.status).collect::<BTreeSet<_>>();
    let actual_statuses = histories
        .iter()
        .filter_map(|h| match &h.outcome {
            OwnO0TypedVectorOutcome::Returned(a) => Some(a.elf.exit),
            OwnO0TypedVectorOutcome::Incomplete { .. } => None,
        })
        .collect::<BTreeSet<_>>();
    let report = OwnO0TypedVectorModelReport {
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
