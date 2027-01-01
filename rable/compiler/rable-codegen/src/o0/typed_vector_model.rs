//! Opt-in linked typed-Vector report, bounded by the original prepared graph.
//! Exact caller/entry, the original fixed runtime relocation correspondence,
//! and all modeled effects are checked. The compiler-owned Rust runtime
//! remains trusted input; this data-only report is not executable admission.
use super::{
    experimental::OwnO0Error,
    experimental_effect::OwnO0EffectObjectRoute,
    typed_resource_abi::{TypedProfile, TypedResourceAbi},
    typed_vector_reloc::TypedVectorObject,
    typed_vector_retained::{FUEL, Retained},
    typed_vector_runtime_binding::{RuntimeCorrespondence, bind_fixed_runtime, bind_startup},
};
use crate::composed_typed_compare as compare;
use rable_logic::PreparedComposedTypedMachineLayout;
use rable_semantics::{
    ComposedTypedObservation, ResourceFixtureAllocation as A, model_closed_composed_typed_elf,
};
use std::collections::BTreeSet;

type R<T> = Result<T, String>;
fn err(reason: &str) -> String {
    format!("own O0 generic typed Vector report: {reason}")
}

/// The complete, independently compared actual model observation, or the
/// exact existing incomplete-response classification. Incomplete histories
/// do not claim a completed state or a per-allocation-site runtime certificate.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum OwnO0TypedVectorOutcome {
    Returned(ComposedTypedObservation),
    Incomplete { consumed: usize, diagnostic: String },
}

#[derive(Clone, Debug, Eq, PartialEq)]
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

struct CheckedTypedVector<'p> {
    report: OwnO0TypedVectorModelReport<'p>,
    runtime: Vec<u8>,
    held: Retained,
}

// The only model gate, shared by the report-only and immutable linked-data
// APIs. Never authenticate externally supplied schedules, bytes or paths.
fn checked_model_candidate<'p>(
    proof: &'p PreparedComposedTypedMachineLayout<'p>,
    route: OwnO0EffectObjectRoute,
) -> Result<CheckedTypedVector<'p>, OwnO0Error> {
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
    Ok(CheckedTypedVector {
        report,
        runtime,
        held: retained,
    })
}

/// Verify the finite exact original typed Vector graph using an own ET_REL
/// caller and the existing fixed runtime. No fixture whitelist, user-supplied
/// schedules/bytes/path, old caller fallback, or generated process launch.
/// Uses private temporary linker output solely for bounded machine modeling.
/// The report alone deliberately retains no linked bytes.
pub fn validate_experimental_own_typed_vector_model<'p>(
    proof: &'p PreparedComposedTypedMachineLayout<'p>,
    route: OwnO0EffectObjectRoute,
) -> Result<OwnO0TypedVectorModelReport<'p>, OwnO0Error> {
    Ok(checked_model_candidate(proof, route)?.report)
}

/// Immutable linked model data for one original sealed typed Vector proof.
/// Created only by the same complete bounded model gate as the report-only API.
/// It has no path, execution or publication method, NativeReady marker, or
/// fallback to the old caller generator. The original Rust runtime remains a
/// trusted compiler-owned input. Its text relocations and initial STATE are
/// bound; nonexecuted unwind data is not a full CIE/FDE rewrite certificate.
pub struct OwnO0TypedVectorLinkedArtifact<'p> {
    proof: &'p PreparedComposedTypedMachineLayout<'p>,
    runtime: Box<[u8]>,
    original_runtime: Box<[u8]>,
    bytes: Box<[u8]>,
    readback: Box<[u8]>,
    report: OwnO0TypedVectorModelReport<'p>,
    report_seal: OwnO0TypedVectorModelReport<'p>,
}

impl std::fmt::Debug for OwnO0TypedVectorLinkedArtifact<'_> {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        out.debug_struct("OwnO0TypedVectorLinkedArtifact")
            .field("byte_len", &self.bytes.len())
            .field("report", &self.report)
            .finish_non_exhaustive()
    }
}

impl<'p> OwnO0TypedVectorModelReport<'p> {
    // A private copy is not an admission token or a separately constructible
    // public report. Preserve full observations, including exact incomplete
    // diagnostics and proof identity, not merely summary counts/statuses.
    fn sealed_copy(&self) -> Self {
        Self {
            proof: self.proof,
            growth_bound: self.growth_bound,
            histories: self.histories.clone(),
            statuses: self.statuses.clone(),
            runtime: self.runtime,
        }
    }

    fn same_evidence(&self, original: &Self) -> bool {
        std::ptr::eq(self.proof, original.proof)
            && self.growth_bound == original.growth_bound
            && self.histories == original.histories
            && self.statuses == original.statuses
            && self.runtime == original.runtime
    }
}

impl OwnO0TypedVectorModelReport<'_> {
    fn replay_histories(
        &self,
        proof: &PreparedComposedTypedMachineLayout<'_>,
        descriptor: &rable_semantics::ComposedTypedFixturePlan,
        mut observe: impl FnMut(&[A]) -> R<ComposedTypedObservation>,
    ) -> R<()> {
        // Reuse the same original independent comparator as construction;
        // never infer an expected observation from an emitted caller or
        // accept a self-consistent forged copy of both private seals.
        let mut next_history = 0;
        let facts = compare::compare_all(proof, descriptor, |schedule| {
            let held = self
                .histories
                .get(next_history)
                .ok_or_else(|| err("original Vector schedule absent"))?;
            if held.schedule != schedule {
                return Err(err("retained Vector schedule order differs"));
            }
            next_history += 1;
            let actual = observe(schedule);
            let matches = match (&held.outcome, &actual) {
                (OwnO0TypedVectorOutcome::Returned(expected), Ok(observed)) => expected == observed,
                (
                    OwnO0TypedVectorOutcome::Incomplete {
                        consumed,
                        diagnostic,
                    },
                    Err(observed),
                ) => *consumed == schedule.len() && diagnostic == observed,
                _ => false,
            };
            if !matches {
                return Err(err(
                    "exact retained Vector history differs from model replay",
                ));
            }
            // The comparator still independently judges complete and
            // incomplete histories from the original proof and byte model.
            // Matching diagnostic text alone is never a completed result.
            actual
        })
        .map_err(|why| why.to_string())?;
        let statuses = facts.iter().map(|f| f.status).collect::<BTreeSet<_>>();
        if facts.len() != 1usize << proof.max_growth_responses()
            || next_history != self.histories.len()
            || statuses != self.statuses
        {
            return Err(err("retained Vector proof outcomes differ"));
        }
        Ok(())
    }
}

impl OwnO0TypedVectorLinkedArtifact<'_> {
    /// Read-only bytes of the exact linker image observed by all original
    /// model histories. This is model data, not an execution-ready token.
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub fn report(&self) -> &OwnO0TypedVectorModelReport<'_> {
        &self.report
    }

    pub fn route(&self) -> OwnO0EffectObjectRoute {
        self.report.route()
    }

    /// Check construction provenance and the whole retained image/report.
    /// Reconstruct the original proof-bound own ET_REL caller and verify its
    /// actual linked relocation targets, original startup, and fixed runtime
    /// correspondence. Never links or executes a second image; require the
    /// report to match its seal and replay every original full and shorter
    /// source/byte/decoded history on these same immutable bytes.
    pub fn check_binding(
        &self,
        proof: &PreparedComposedTypedMachineLayout<'_>,
        route: OwnO0EffectObjectRoute,
    ) -> Result<(), OwnO0Error> {
        self.report.check_binding(proof, route)?;
        let check = || -> R<()> {
            if !std::ptr::eq(self.proof, proof)
                || proof.capacity_limit() != 64
                || proof.max_growth_responses() > 3
                || self.bytes.is_empty()
                || self.bytes != self.readback
                || self.runtime != self.original_runtime
                || !self.report.same_evidence(&self.report_seal)
                || self.report.growth_bound != proof.max_growth_responses()
                || self.report.history_counts()
                    != (
                        1usize << self.report.growth_bound,
                        (1usize << self.report.growth_bound) - 1,
                    )
            {
                return Err(err(
                    "retained original proof, runtime, whole image or full report differs",
                ));
            }
            let abi = TypedResourceAbi::new(TypedProfile::Vector(proof))?;
            let candidate = TypedVectorObject::build(&abi)?;
            candidate.check(&abi)?;
            candidate.validate_fixed_runtime(&self.runtime)?;
            candidate.bind_linked_image(&self.bytes)?;
            bind_startup(&self.bytes)?;
            if bind_fixed_runtime(&self.runtime, &self.bytes)? != self.report.runtime {
                return Err(err(
                    "retained linked runtime correspondence differs from report",
                ));
            }
            self.report
                .replay_histories(proof, candidate.descriptor(), |schedule| {
                    model_closed_composed_typed_elf(
                        &self.bytes,
                        FUEL,
                        candidate.descriptor(),
                        schedule,
                    )
                })?;
            candidate.bind_linked_image(&self.bytes)?;
            bind_startup(&self.bytes)?;
            if bind_fixed_runtime(&self.runtime, &self.bytes)? != self.report.runtime {
                return Err(err(
                    "retained Vector runtime correspondence differs after replay",
                ));
            }
            Ok(())
        };
        check().map_err(OwnO0Error::BindingRejected)
    }
}

/// Return only the exact immutable linked data already accepted by the
/// complete original Vector model gate. A final independent readback from
/// the held inode must match; the private mode0400 file/directory are removed
/// before return. No path, generated process, fallback, or public build route.
pub fn compile_experimental_own_typed_vector_linked<'p>(
    proof: &'p PreparedComposedTypedMachineLayout<'p>,
    route: OwnO0EffectObjectRoute,
) -> Result<OwnO0TypedVectorLinkedArtifact<'p>, OwnO0Error> {
    let CheckedTypedVector {
        report,
        runtime,
        held,
    } = checked_model_candidate(proof, route)?;
    let readback = held.readback().map_err(OwnO0Error::BindingRejected)?;
    held.check().map_err(OwnO0Error::BindingRejected)?;
    if readback != held.bytes {
        return Err(OwnO0Error::BindingRejected(err(
            "final whole image readback differs",
        )));
    }
    let bytes = held.bytes.clone().into_boxed_slice();
    drop(held);
    let report_seal = report.sealed_copy();
    let runtime = runtime.into_boxed_slice();
    let artifact = OwnO0TypedVectorLinkedArtifact {
        proof,
        original_runtime: runtime.clone(),
        runtime,
        bytes,
        readback: readback.into_boxed_slice(),
        report,
        report_seal,
    };
    artifact.check_binding(proof, route)?;
    Ok(artifact)
}

#[cfg(test)]
mod artifact_tests {
    use super::*;
    use object_reader::{Object, ObjectSection, ObjectSymbol, SymbolKind, read::elf::ElfFile64};
    use rable_logic::{
        prepare_composed_byte_graph, prepare_composed_typed_machine_layout, verify_sequence_module,
    };
    use rable_mir::owned_sequence;

    // Change only private in-memory data. Neither originals nor substitutions
    // are executed. Alter both image copies in some cases to demonstrate that
    // the direct independent binding remains required beyond identity seals.
    #[test]
    fn exact_typed_vector_linked_artifact_rejects_detached_and_changed_evidence_no_launch() {
        let source =
            include_str!("../../../rable-logic/tests/fixtures/typed_sample_fresh_take_return.rb");
        let source = source.replace("173", "137").replace("-32768", "-1234");
        let source = owned_sequence::lower_module(&rable_syntax::parse(&source).unwrap()).unwrap();
        let proof = verify_sequence_module(&source).unwrap();
        let graph = prepare_composed_byte_graph(&proof).unwrap();
        let plan = prepare_composed_typed_machine_layout(&graph).unwrap();
        let duplicate = prepare_composed_typed_machine_layout(&graph).unwrap();
        let route = OwnO0EffectObjectRoute::TypedVector;
        let mut a = compile_experimental_own_typed_vector_linked(&plan, route).unwrap();
        let detached = compile_experimental_own_typed_vector_linked(&duplicate, route).unwrap();
        assert_eq!(
            a.report.checked_statuses(),
            detached.report.checked_statuses()
        );
        a.check_binding(&plan, route).unwrap();
        assert!(a.check_binding(&duplicate, route).is_err());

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

        // Whole-image seal, including bytes outside modeled effects.
        a.bytes[0] ^= 1;
        assert!(a.check_binding(&plan, route).is_err());
        a.bytes[0] ^= 1;
        // Exact original runtime and original-runtime seal must remain equal.
        let original_at = offset(&a.runtime, "rable_buffer_write");
        a.runtime[original_at] ^= 1;
        assert!(a.check_binding(&plan, route).is_err());
        a.original_runtime[original_at] ^= 1;
        // Even when private provenance copies agree, object-to-image
        // correspondence still detects changed original code.
        assert!(a.check_binding(&plan, route).is_err());
        a.runtime[original_at] ^= 1;
        a.original_runtime[original_at] ^= 1;

        for at in [
            offset(a.bytes(), "rable_main"),
            offset(a.bytes(), "_start") + 1,
            offset(a.bytes(), "rable_buffer_write"),
            offset(a.bytes(), &state_name) + 512,
        ] {
            a.bytes[at] ^= 1;
            a.readback[at] ^= 1;
            assert!(a.check_binding(&plan, route).is_err());
            a.bytes[at] ^= 1;
            a.readback[at] ^= 1;
        }

        // Detached report with equal summary counts/results but different
        // original borrowed prepared proof cannot confer authority.
        let original = std::mem::replace(&mut a.report, detached.report);
        assert!(a.check_binding(&plan, route).is_err());
        a.report = original;

        // Change only one full actual observation while preserving all
        // schedule counts / checked statuses and the whole linked image.
        let changed = a
            .report
            .histories
            .iter_mut()
            .find_map(|h| match &mut h.outcome {
                OwnO0TypedVectorOutcome::Returned(actual) => Some(actual),
                OwnO0TypedVectorOutcome::Incomplete { .. } => None,
            })
            .unwrap();
        changed.elf.instructions += 1;
        assert!(a.check_binding(&plan, route).is_err());
        a.report = a.report_seal.sealed_copy();
        // And an incomplete observation cannot be silently relabelled.
        let changed = a
            .report
            .histories
            .iter_mut()
            .find_map(|h| match &mut h.outcome {
                OwnO0TypedVectorOutcome::Incomplete { diagnostic, .. } => Some(diagnostic),
                OwnO0TypedVectorOutcome::Returned(_) => None,
            })
            .unwrap();
        changed.push_str(" changed");
        assert!(a.check_binding(&plan, route).is_err());
        a.report = a.report_seal.sealed_copy();
        a.check_binding(&plan, route).unwrap();
    }

    #[test]
    fn exact_typed_vector_paired_report_seals_reject_full_and_incomplete_replay_mutations_no_launch()
     {
        let source =
            include_str!("../../../rable-logic/tests/fixtures/typed_sample_fresh_take_return.rb");
        let source = source.replace("173", "137").replace("-32768", "-1234");
        let source = owned_sequence::lower_module(&rable_syntax::parse(&source).unwrap()).unwrap();
        let proof = verify_sequence_module(&source).unwrap();
        let graph = prepare_composed_byte_graph(&proof).unwrap();
        let plan = prepare_composed_typed_machine_layout(&graph).unwrap();
        let route = OwnO0EffectObjectRoute::TypedVector;
        let mut a = compile_experimental_own_typed_vector_linked(&plan, route).unwrap();
        let original = a.report.sealed_copy();
        assert_eq!(
            a.report.history_counts(),
            (
                1usize << plan.max_growth_responses(),
                (1usize << plan.max_growth_responses()) - 1
            )
        );
        // Both private report copies agree, counts/statuses and exact image
        // are unchanged. Only independent same-image replay can reject them.
        for report in [&mut a.report, &mut a.report_seal] {
            let growth_bound = report.growth_bound;
            let changed = report
                .histories
                .iter_mut()
                .filter(|h| h.schedule.len() == growth_bound)
                .find_map(|h| match &mut h.outcome {
                    OwnO0TypedVectorOutcome::Returned(o) => Some(o),
                    OwnO0TypedVectorOutcome::Incomplete { .. } => None,
                })
                .unwrap();
            changed.elf.instructions += 1;
        }
        assert!(a.report.same_evidence(&a.report_seal));
        assert!(a.check_binding(&plan, route).is_err());
        a.report = original.sealed_copy();
        a.report_seal = original.sealed_copy();
        for report in [&mut a.report, &mut a.report_seal] {
            let changed = report
                .histories
                .iter_mut()
                .find_map(|h| match &mut h.outcome {
                    OwnO0TypedVectorOutcome::Returned(o) => Some(o),
                    OwnO0TypedVectorOutcome::Incomplete { .. } => None,
                })
                .unwrap();
            assert!(changed.events.pop().is_some()); // full exit and counts unchanged
        }
        assert!(a.report.same_evidence(&a.report_seal));
        assert!(a.check_binding(&plan, route).is_err());
        a.report = original.sealed_copy();
        a.report_seal = original.sealed_copy();
        for report in [&mut a.report, &mut a.report_seal] {
            report.histories.swap(0, 1);
        }
        assert!(a.report.same_evidence(&a.report_seal));
        assert!(a.check_binding(&plan, route).is_err());
        a.report = original.sealed_copy();
        a.report_seal = original.sealed_copy();
        for report in [&mut a.report, &mut a.report_seal] {
            let changed = report
                .histories
                .iter_mut()
                .find_map(|h| match &mut h.outcome {
                    OwnO0TypedVectorOutcome::Incomplete { diagnostic, .. } => Some(diagnostic),
                    OwnO0TypedVectorOutcome::Returned(_) => None,
                })
                .unwrap();
            changed.push_str(" changed");
        }
        assert!(a.report.same_evidence(&a.report_seal));
        assert!(a.check_binding(&plan, route).is_err());
        a.report = original.sealed_copy();
        a.report_seal = original.sealed_copy();
        for report in [&mut a.report, &mut a.report_seal] {
            let changed = report
                .histories
                .iter_mut()
                .find_map(|h| match &mut h.outcome {
                    OwnO0TypedVectorOutcome::Incomplete { consumed, .. } => Some(consumed),
                    OwnO0TypedVectorOutcome::Returned(_) => None,
                })
                .unwrap();
            *changed += 1;
        }
        assert!(a.report.same_evidence(&a.report_seal));
        assert!(a.check_binding(&plan, route).is_err());
        a.report = original.sealed_copy();
        a.report_seal = original;
        a.check_binding(&plan, route).unwrap();
    }
}

#[cfg(feature = "own-o0-composed-ordinary-held-preflight")]
pub(crate) mod held_preflight;
