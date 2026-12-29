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
    typed_vector_retained::{ClosedTypedReadback, FUEL, Retained},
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
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum OwnO0TypedMutationOutcome {
    Returned(ComposedMutationObservation),
    Incomplete { consumed: usize, diagnostic: String },
}

#[derive(Clone, Debug, Eq, PartialEq)]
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

struct CheckedTypedMutation<'p> {
    report: OwnO0TypedMutationModelReport<'p>,
    runtime: Vec<u8>,
    held: Retained,
}

// The only original complete source/machine history gate, shared by
// report-only and immutable linked-data endpoints. No external evidence.
fn checked_model_candidate<'p>(
    proof: &'p PreparedComposedMutationMachineLayout<'p>,
    route: OwnO0EffectObjectRoute,
) -> Result<CheckedTypedMutation<'p>, OwnO0Error> {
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
    Ok(CheckedTypedMutation {
        report,
        runtime,
        held: retained,
    })
}

/// Explicit finite linked-model route for one original composed mutation
/// proof: transfer/fresh typed owner calls, typed Pop/Replace exits and
/// original independent reference effects. No fixture equality, alternate
/// producer, external runtime/schedules/bytes/path or generated host run.
/// Existing typed mutation preparation bounds and runtime mode are unchanged.
/// The report alone deliberately retains no linked bytes.
pub fn validate_experimental_own_typed_mutation_model<'p>(
    proof: &'p PreparedComposedMutationMachineLayout<'p>,
    route: OwnO0EffectObjectRoute,
) -> Result<OwnO0TypedMutationModelReport<'p>, OwnO0Error> {
    Ok(checked_model_candidate(proof, route)?.report)
}

/// Immutable linked model data for one original sealed composed typed
/// mutation proof and its entire bounded schedule inventory. This uses the
/// same accepted source/decoded/runtime gate as the report-only API. No path,
/// execution/publication method, NativeReady marker or alternate runtime
/// producer is provided. Nonexecuted unwind metadata is not a full CIE/FDE
/// rewrite certificate; the compiler-owned Rust runtime remains trusted.
pub struct OwnO0TypedMutationLinkedArtifact<'p> {
    proof: &'p PreparedComposedMutationMachineLayout<'p>,
    runtime: Box<[u8]>,
    original_runtime: Box<[u8]>,
    bytes: Box<[u8]>,
    readback: Box<[u8]>,
    report: OwnO0TypedMutationModelReport<'p>,
    report_seal: OwnO0TypedMutationModelReport<'p>,
}
impl std::fmt::Debug for OwnO0TypedMutationLinkedArtifact<'_> {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        out.debug_struct("OwnO0TypedMutationLinkedArtifact")
            .field("byte_len", &self.bytes.len())
            .field("report", &self.report)
            .finish_non_exhaustive()
    }
}

impl<'p> OwnO0TypedMutationModelReport<'p> {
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

impl OwnO0TypedMutationLinkedArtifact<'_> {
    /// Read-only whole image used by the exact complete original model gate.
    /// This model data is not an executable admission or host process token.
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub fn report(&self) -> &OwnO0TypedMutationModelReport<'_> {
        &self.report
    }

    pub fn route(&self) -> OwnO0EffectObjectRoute {
        self.report.route()
    }

    /// Check exact original proof/route, whole runtime and image readback,
    /// complete report and schedule evidence. Reconstruct the original
    /// caller, bind the same typed-tail runtime and startup, and compare
    /// the independent source/model replay on the same immutable bytes with
    /// each retained actual full or incomplete observation. No relink,
    /// alternate producer, external runtime or generated process is used.
    pub fn check_binding(
        &self,
        proof: &PreparedComposedMutationMachineLayout<'_>,
        route: OwnO0EffectObjectRoute,
    ) -> Result<(), OwnO0Error> {
        self.report.check_binding(proof, route)?;
        let check = || -> R<()> {
            let k = proof.max_growth_responses();
            if !std::ptr::eq(self.proof, proof)
                || proof.capacity_limit() != 64
                || k > 3
                || self.bytes.is_empty()
                || self.bytes != self.readback
                || self.runtime != self.original_runtime
                || !self.report.same_evidence(&self.report_seal)
                || self.report.growth_bound != k
                || self.report.history_counts() != (1usize << k, (1usize << k) - 1)
            {
                return Err(err(
                    "retained original mutation proof, schedule, whole image/runtime or full report differs",
                ));
            }
            let abi = TypedResourceAbi::new(TypedProfile::Mutation(proof))?;
            let candidate = TypedMutationObject::build(&abi)?;
            candidate.check(&abi)?;
            candidate.validate_fixed_runtime(&self.runtime)?;
            candidate.bind_linked_image(&self.bytes)?;
            bind_tail_export(&self.bytes)?;
            if bind_typed_tail_runtime(&self.runtime, &self.bytes)? != self.report.runtime {
                return Err(err(
                    "retained typed-tail correspondence differs from report",
                ));
            }
            let facts = compare_mixed_all(proof, candidate.descriptor(), |schedule| {
                let held = self
                    .report
                    .histories
                    .iter()
                    .find(|h| h.schedule == schedule)
                    .ok_or_else(|| err("original mutation schedule absent"))?;
                let actual = model_closed_composed_mutation_elf(
                    &self.bytes,
                    FUEL,
                    candidate.descriptor(),
                    schedule,
                );
                let matches = match (&held.outcome, &actual) {
                    (OwnO0TypedMutationOutcome::Returned(expected), Ok(observed)) => {
                        expected == observed
                    }
                    (
                        OwnO0TypedMutationOutcome::Incomplete {
                            consumed,
                            diagnostic,
                        },
                        Err(observed),
                    ) => *consumed == schedule.len() && diagnostic == observed,
                    _ => false,
                };
                if !matches {
                    return Err(err(
                        "exact retained mutation history differs from model replay",
                    ));
                }
                actual
            })?;
            let statuses = facts.iter().map(|f| f.status).collect::<BTreeSet<_>>();
            if facts.len() != 1usize << k || statuses != self.report.statuses {
                return Err(err("retained mutation proof outcomes differ"));
            }
            Ok(())
        };
        check().map_err(OwnO0Error::BindingRejected)
    }
}

/// Return immutable whole data only from the same complete mutation model
/// candidate. Independently read back the held regular image, verify its
/// bytes and close/remove the private temporary storage before returning.
/// No user path, externally supplied evidence or execution/publication.
pub fn compile_experimental_own_typed_mutation_linked<'p>(
    proof: &'p PreparedComposedMutationMachineLayout<'p>,
    route: OwnO0EffectObjectRoute,
) -> Result<OwnO0TypedMutationLinkedArtifact<'p>, OwnO0Error> {
    let CheckedTypedMutation {
        report,
        runtime,
        held,
    } = checked_model_candidate(proof, route)?;
    let ClosedTypedReadback { bytes, readback } = held
        .readback_and_close()
        .map_err(OwnO0Error::BindingRejected)?;
    let runtime = runtime.into_boxed_slice();
    let artifact = OwnO0TypedMutationLinkedArtifact {
        proof,
        original_runtime: runtime.clone(),
        runtime,
        bytes,
        readback,
        report_seal: report.sealed_copy(),
        report,
    };
    artifact.check_binding(proof, route)?;
    Ok(artifact)
}

#[cfg(test)]
mod artifact_tests {
    use super::*;
    use rable_logic::{
        prepare_composed_mutation_graph, prepare_composed_mutation_machine_layout,
        verify_sequence_module,
    };
    use rable_mir::owned_sequence;

    // In-memory changes only, never executing generated or substituted
    // code. Mutating both private evidence copies cannot replace the
    // independent exact source, runtime and decoded model checks.
    #[test]
    fn exact_typed_mutation_linked_artifact_rejects_detached_and_changed_evidence_no_launch() {
        let source = include_str!("../../../../examples/closed-typed-sequence/composed-mixed.rb");
        let source = source.replace("41", "49").replace("-32768", "-1234");
        let source = owned_sequence::lower_module(&rable_syntax::parse(&source).unwrap()).unwrap();
        let proof = verify_sequence_module(&source).unwrap();
        let graph = prepare_composed_mutation_graph(&proof).unwrap();
        let plan = prepare_composed_mutation_machine_layout(&graph).unwrap();
        let duplicate = prepare_composed_mutation_machine_layout(&graph).unwrap();
        let route = OwnO0EffectObjectRoute::TypedMutation;
        let mut a = compile_experimental_own_typed_mutation_linked(&plan, route).unwrap();
        let detached = compile_experimental_own_typed_mutation_linked(&duplicate, route).unwrap();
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

        // Plain-mode substitution cannot enter the exact typed mutation
        // typed-tail catalog even when both private runtime copies agree.
        let plain = crate::buffer_link::compile_buffer_runtime(false, false)
            .unwrap()
            .into_boxed_slice();
        let old_runtime = std::mem::replace(&mut a.runtime, plain.clone());
        let old_seal = std::mem::replace(&mut a.original_runtime, plain);
        assert!(a.check_binding(&plan, route).is_err());
        a.runtime = old_runtime;
        a.original_runtime = old_seal;

        a.bytes[0] ^= 1;
        assert!(a.check_binding(&plan, route).is_err());
        a.bytes[0] ^= 1;
        for at in [
            offset(&a.runtime, TYPED_TRUNCATE_TAIL_NAME),
            offset(&a.runtime, TYPED_TRUNCATE_TAIL_NAME) + 0x106,
            offset(&a.runtime, &state_name) + 512,
        ] {
            a.runtime[at] ^= 1;
            assert!(a.check_binding(&plan, route).is_err());
            a.original_runtime[at] ^= 1;
            assert!(a.check_binding(&plan, route).is_err());
            a.runtime[at] ^= 1;
            a.original_runtime[at] ^= 1;
        }
        let call_offsets = [
            offset(a.bytes(), "rable_main"),
            offset(a.bytes(), "_start") + 1,
            offset(a.bytes(), TYPED_TRUNCATE_TAIL_NAME),
            offset(a.bytes(), TYPED_TRUNCATE_TAIL_NAME) + 0x13,
            offset(a.bytes(), TYPED_TRUNCATE_TAIL_NAME) + 0x109,
            offset(a.bytes(), &state_name) + 512,
        ];
        for at in call_offsets {
            a.bytes[at] ^= 1;
            a.readback[at] ^= 1;
            assert!(a.check_binding(&plan, route).is_err());
            a.bytes[at] ^= 1;
            a.readback[at] ^= 1;
        }

        let original = std::mem::replace(&mut a.report, detached.report);
        assert!(a.check_binding(&plan, route).is_err());
        a.report = original;

        // Both evidence copies may agree, but exact runtime facts are
        // independently rebound and all observations replayed from the
        // original source and the same immutable machine image.
        let original = a.report.sealed_copy();
        a.report.runtime.relative += 1;
        a.report_seal.runtime.relative += 1;
        assert!(a.check_binding(&plan, route).is_err());
        a.report = original.sealed_copy();
        a.report_seal = original.sealed_copy();

        for report in [&mut a.report, &mut a.report_seal] {
            let h = report
                .histories
                .iter_mut()
                .find(|h| h.schedule == [A::Available; 3])
                .unwrap();
            let OwnO0TypedMutationOutcome::Returned(actual) = &mut h.outcome else {
                panic!("expected full actual mutation");
            };
            actual.mutations[1].live[0].bytes[0] ^= 1;
        }
        assert!(a.check_binding(&plan, route).is_err());
        a.report = original.sealed_copy();
        a.report_seal = original.sealed_copy();

        for report in [&mut a.report, &mut a.report_seal] {
            let changed = report
                .histories
                .iter_mut()
                .find_map(|h| match &mut h.outcome {
                    OwnO0TypedMutationOutcome::Returned(actual) => Some(actual),
                    OwnO0TypedMutationOutcome::Incomplete { .. } => None,
                })
                .unwrap();
            changed.ordinary.elf.instructions += 1;
        }
        assert!(a.check_binding(&plan, route).is_err());
        a.report = original.sealed_copy();
        a.report_seal = original.sealed_copy();

        for report in [&mut a.report, &mut a.report_seal] {
            let changed = report
                .histories
                .iter_mut()
                .find_map(|h| match &mut h.outcome {
                    OwnO0TypedMutationOutcome::Incomplete { diagnostic, .. } => Some(diagnostic),
                    OwnO0TypedMutationOutcome::Returned(_) => None,
                })
                .unwrap();
            changed.push_str(" changed");
        }
        assert!(a.check_binding(&plan, route).is_err());
        a.report = original.sealed_copy();
        a.report_seal = original;
        a.check_binding(&plan, route).unwrap();
    }
}
