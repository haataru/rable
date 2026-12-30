//! Opt-in finite TextAppend linked model, with the original sealed Append
//! proof, exactly checked caller/startup/exports and original independent
//! source/byte/proof/decoded history comparison. The compiler-owned
//! bulk+UTF8 runtime is bound to the same retained image before and after the
//! histories, including all exported text relocations, UTF8 tables and STATE.
//! No immutable artifact, publication, native execution or fallback.
use super::{
    experimental::OwnO0Error,
    typed_resource_abi::{TypedProfile, TypedResourceAbi},
    typed_text_actual_validate::descriptor,
    typed_text_loan_emit::Kind,
    typed_text_loan_reloc::Candidate,
    typed_text_runtime_binding::bind_append_runtime,
    typed_vector_retained::{FUEL, Retained},
};
use crate::composed_text_model::{
    compare::{self, History},
    differential::exhausted,
};
use rable_logic::{PreparedComposedTextAppendLayout, SequenceModuleSite};
use rable_semantics::{
    ResourceFixtureAllocation as A, TextTypedAppendDecodedObservation, TextTypedAppendFixturePlan,
    model_closed_text_append_elf,
};
use std::collections::BTreeSet;

// Data-only counts, not a proof or a capability to admit either runtime.
pub use super::typed_text_runtime_binding::OwnO0TypedTextRuntimeCorrespondence as OwnO0TypedAppendRuntimeCorrespondence;

fn err(reason: &str) -> String {
    format!("own O0 generic TextAppend model report: {reason}")
}

/// A completed independently compared decoded observation or a typed
/// missing-response outcome. The latter reports the source exhaustion site
/// and exact consumed policy, not a decoded partial machine trace.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum OwnO0TypedAppendOutcome {
    Returned(TextTypedAppendDecodedObservation),
    Incomplete {
        consumed: usize,
        source_site: SequenceModuleSite,
        diagnostic: String,
    },
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OwnO0TypedAppendHistory {
    schedule: Vec<A>,
    outcome: OwnO0TypedAppendOutcome,
}
impl OwnO0TypedAppendHistory {
    pub fn schedule(&self) -> &[A] {
        &self.schedule
    }

    pub fn outcome(&self) -> &OwnO0TypedAppendOutcome {
        &self.outcome
    }
}

/// Data-only, proof-bound finite Append model report. No path, retained image,
/// artifact/execution token. Correspondence covers original exported runtime
/// text, relocations, STATE and readonly tables, not Rust runtime semantics
/// or linker rewriting of unwind records.
#[derive(Debug)]
pub struct OwnO0TypedAppendModelReport<'p> {
    proof: &'p PreparedComposedTextAppendLayout<'p>,
    growth_bound: usize,
    runtime: OwnO0TypedAppendRuntimeCorrespondence,
    histories: Vec<OwnO0TypedAppendHistory>,
    statuses: BTreeSet<u8>,
    normal_status: u8,
}

impl OwnO0TypedAppendModelReport<'_> {
    pub fn check_binding(
        &self,
        proof: &PreparedComposedTextAppendLayout<'_>,
    ) -> Result<(), OwnO0Error> {
        if !std::ptr::eq(self.proof, proof) {
            return Err(OwnO0Error::BindingRejected(err(
                "original prepared TextAppend proof differs",
            )));
        }
        Ok(())
    }

    pub fn histories(&self) -> &[OwnO0TypedAppendHistory] {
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

    pub fn runtime_correspondence(&self) -> OwnO0TypedAppendRuntimeCorrespondence {
        self.runtime
    }

    pub fn checked_statuses(&self) -> &BTreeSet<u8> {
        &self.statuses
    }

    pub fn modeled_normal_status(&self) -> u8 {
        self.normal_status
    }
}

fn collect_model_report<'p>(
    proof: &'p PreparedComposedTextAppendLayout<'p>,
    desc: &TextTypedAppendFixturePlan,
    runtime: OwnO0TypedAppendRuntimeCorrespondence,
    mut observe: impl FnMut(&[A]) -> Result<TextTypedAppendDecodedObservation, String>,
) -> Result<OwnO0TypedAppendModelReport<'p>, OwnO0Error> {
    let growth_bound = proof.max_growth_responses();
    let mut observations = Vec::new();
    let facts = compare::compare_all_append(proof, desc, |schedule| {
        let actual = observe(schedule);
        observations.push((schedule.to_vec(), actual.clone()));
        actual
    })
    .map_err(OwnO0Error::ModelRejected)?;
    let mut histories = Vec::<OwnO0TypedAppendHistory>::new();
    let mut statuses = BTreeSet::new();
    let (mut short_complete, mut short_exhausted) = (0, 0);
    for (schedule, actual) in observations {
        if schedule.len() > growth_bound || histories.iter().any(|h| h.schedule == schedule) {
            return Err(OwnO0Error::ModelRejected(err(
                "duplicate or oversized history",
            )));
        }
        // The unchanged compare_all_append has already checked exact full
        // source, byte, proof, decoded owner/call/UTF8/Append effects and prefix
        // continuation. Reconstruct the source site only for incomplete
        // history classification, never pretend a full partial x86 trace.
        let outcome = match actual {
            Ok(actual) => {
                statuses.insert(actual.text.elf.exit);
                if schedule.len() < growth_bound {
                    short_complete += 1;
                }
                OwnO0TypedAppendOutcome::Returned(actual)
            }
            Err(diagnostic) if schedule.len() < growth_bound && exhausted(&diagnostic) => {
                let History::Exhausted { site, .. } =
                    compare::history(proof, &schedule).map_err(OwnO0Error::ModelRejected)?
                else {
                    return Err(OwnO0Error::ModelRejected(err(
                        "decoded incomplete lacks source exhaustion",
                    )));
                };
                short_exhausted += 1;
                OwnO0TypedAppendOutcome::Incomplete {
                    consumed: schedule.len(),
                    source_site: site,
                    diagnostic,
                }
            }
            Err(_) => {
                return Err(OwnO0Error::ModelRejected(err(
                    "unexpected incomplete history",
                )));
            }
        };
        histories.push(OwnO0TypedAppendHistory { schedule, outcome });
    }
    let report = OwnO0TypedAppendModelReport {
        proof,
        growth_bound,
        runtime,
        histories,
        statuses,
        normal_status: facts.normal,
    };
    if report.history_counts() != (1usize << growth_bound, (1usize << growth_bound) - 1)
        || (
            facts.growth,
            facts.count,
            facts.short_complete,
            facts.short_exhausted,
        ) != (
            growth_bound,
            1usize << growth_bound,
            short_complete,
            short_exhausted,
        )
        || !report.statuses.contains(&facts.normal)
    {
        return Err(OwnO0Error::ModelRejected(err(
            "exact schedule inventory differs",
        )));
    }
    report.check_binding(proof)?;
    Ok(report)
}

/// Original finite Append model only: all admitted stored Append sites,
/// original K<=3 and 64 byte bound, source/owner/effect proofs (whole-owner loans excluded),
/// independent source/byte/proof/decoded histories. No fixed source equality,
/// alternate runtime producer, path, artifact or execution token. The
/// compiler-owned runtime uses the separately measured UTF8+bulk catalog,
/// not the plain Text or File runtime. The image is not published.
pub fn validate_experimental_own_typed_append_model<'p>(
    proof: &'p PreparedComposedTextAppendLayout<'p>,
) -> Result<OwnO0TypedAppendModelReport<'p>, OwnO0Error> {
    compare::check_scope(proof.graph().verified_module().module())
        .map_err(OwnO0Error::RouteRejected)?;
    if proof.capacity_limit() != 64 || proof.max_growth_responses() > 3 {
        return Err(OwnO0Error::RouteRejected(err(
            "outside original TextAppend bounds",
        )));
    }
    let abi = TypedResourceAbi::new(TypedProfile::TextAppend(proof))
        .map_err(OwnO0Error::RouteRejected)?;
    let candidate = Candidate::build(&abi).map_err(OwnO0Error::RouteRejected)?;
    if candidate.kind() != Kind::TextAppend {
        return Err(OwnO0Error::RouteRejected(err(
            "not original TextAppend source profile",
        )));
    }
    candidate.check(&abi).map_err(OwnO0Error::BindingRejected)?;
    let runtime = crate::buffer_link::compile_buffer_runtime(true, true)
        .map_err(OwnO0Error::BindingRejected)?;
    candidate
        .validate_fixed_runtime(&runtime)
        .map_err(OwnO0Error::BindingRejected)?;
    let retained =
        Retained::link(candidate.object(), &runtime).map_err(OwnO0Error::BindingRejected)?;
    candidate
        .bind_append_report_image(&retained.bytes)
        .map_err(OwnO0Error::BindingRejected)?;
    let desc = descriptor(&candidate).map_err(OwnO0Error::BindingRejected)?;
    // Source descriptor and all stored Append call sites are checked by the
    // unchanged original independent comparator, not by a fixture whitelist.
    let runtime_facts =
        bind_append_runtime(&runtime, &retained.bytes).map_err(OwnO0Error::BindingRejected)?;
    let report = collect_model_report(proof, &desc, runtime_facts, |schedule| {
        retained.check()?;
        let actual = model_closed_text_append_elf(&retained.bytes, FUEL, &desc, schedule);
        retained.check()?;
        actual
    })?;
    retained.check().map_err(OwnO0Error::BindingRejected)?;
    candidate
        .validate_fixed_runtime(&runtime)
        .map_err(OwnO0Error::BindingRejected)?;
    candidate
        .bind_append_report_image(&retained.bytes)
        .map_err(OwnO0Error::BindingRejected)?;
    if bind_append_runtime(&runtime, &retained.bytes).map_err(OwnO0Error::BindingRejected)?
        != report.runtime
    {
        return Err(OwnO0Error::BindingRejected(err(
            "retained Append runtime correspondence changed",
        )));
    }
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;
    use object_reader::{Object, ObjectSection, ObjectSymbol, read::elf::ElfFile64};
    use rable_logic::{
        prepare_composed_text_append_layout, prepare_composed_text_graph, verify_sequence_module,
    };
    use rable_mir::owned_sequence as ir;

    #[test]
    fn exact_append_report_rejects_runtime_mode_caller_startup_and_decoded_owner_mutation_no_launch()
     {
        let (source, normal) = crate::typed_sequence_kernel::own_append_sources()[0];
        let source = ir::lower_module(&rable_syntax::parse(source).unwrap()).unwrap();
        let verified = verify_sequence_module(&source).unwrap();
        let graph = prepare_composed_text_graph(&verified).unwrap();
        let proof = prepare_composed_text_append_layout(&graph).unwrap();
        let abi = TypedResourceAbi::new(TypedProfile::TextAppend(&proof)).unwrap();
        let candidate = Candidate::build(&abi).unwrap();
        let runtime = crate::buffer_link::compile_buffer_runtime(true, true).unwrap();
        candidate.validate_fixed_runtime(&runtime).unwrap();
        for (utf8, bulk) in [(false, false), (true, false), (false, true)] {
            let other = crate::buffer_link::compile_buffer_runtime(utf8, bulk).unwrap();
            assert!(candidate.validate_fixed_runtime(&other).is_err());
        }
        let held = Retained::link(candidate.object(), &runtime).unwrap();
        candidate.bind_append_report_image(&held.bytes).unwrap();
        assert!(candidate.bind_text_report_image(&held.bytes).is_err());
        let image = ElfFile64::<object_reader::Endianness>::parse(&*held.bytes).unwrap();
        for name in ["_start", "rable_main"] {
            let s = image.symbols().find(|s| s.name() == Ok(name)).unwrap();
            let sec = image.section_by_index(s.section_index().unwrap()).unwrap();
            let off =
                usize::try_from(sec.file_range().unwrap().0 + s.address() - sec.address()).unwrap();
            let mut changed = held.bytes.clone();
            changed[off] ^= 1;
            assert!(candidate.bind_append_report_image(&changed).is_err());
        }
        let desc = descriptor(&candidate).unwrap();
        let full = [A::Available; 3];
        let observe = |s: &[A]| {
            held.check()?;
            let actual = model_closed_text_append_elf(&held.bytes, FUEL, &desc, s);
            held.check()?;
            actual
        };
        let runtime_facts = bind_append_runtime(&runtime, &held.bytes).unwrap();
        let report = collect_model_report(&proof, &desc, runtime_facts, observe).unwrap();
        assert_eq!(report.history_counts(), (8, 7));
        assert_eq!(report.modeled_normal_status(), normal);
        let mut bad = desc.clone();
        bad.append_sites[0].role.src_local = bad.append_sites[0].role.dst_local;
        assert!(collect_model_report(&proof, &bad, runtime_facts, observe).is_err());
        let mut wrong = observe(&full).unwrap();
        let event = &mut wrong.appends[0];
        let id = event.source.id;
        event.after.iter_mut().find(|h| h.id == id).unwrap().bytes[0] ^= 1;
        assert_eq!(wrong.text.elf.exit, normal);
        assert!(
            collect_model_report(&proof, &desc, runtime_facts, |s| if s == full {
                Ok(wrong.clone())
            } else {
                observe(s)
            })
            .is_err()
        );
        held.check().unwrap();
        candidate.bind_append_report_image(&held.bytes).unwrap();
    }
}
