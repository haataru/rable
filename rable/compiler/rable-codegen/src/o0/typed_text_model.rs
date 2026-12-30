//! Opt-in linked Text-only model report for the original sealed source
//! graph. Caller body/calls, startup, loader-visible RX symbol extents,
//! runtime relocations, STATE and all three Text-only UTF8 table roles
//! are independently bound on the same retained image. Nonexecuted unwind
//! metadata is not a full CIE/FDE rewrite or Rust compiler correctness proof.
//! There is no immutable image or publication/native authority.
use super::{
    experimental::OwnO0Error,
    typed_resource_abi::{TypedProfile, TypedResourceAbi},
    typed_text_actual_validate::descriptor,
    typed_text_loan_emit::Kind,
    typed_text_loan_reloc::Candidate,
    typed_text_runtime_binding::{OwnO0TypedTextRuntimeCorrespondence, bind_text_runtime},
    typed_vector_retained::{FUEL, Retained},
};
use crate::composed_text_model::{
    compare::{self, History},
    differential::exhausted,
};
use rable_logic::{PreparedComposedTextMachineLayout, SequenceModuleSite};
use rable_semantics::{
    ResourceFixtureAllocation as A, TextTypedObservation, model_closed_text_typed_elf,
};
use std::collections::BTreeSet;

fn err(reason: &str) -> String {
    format!("own O0 generic Text model report: {reason}")
}

/// A completed independently compared decoded observation or a typed
/// missing-response outcome. The latter reports the source exhaustion site
/// and exact consumed policy, not a decoded partial machine trace.
#[derive(Clone, Debug)]
pub enum OwnO0TypedTextOutcome {
    Returned(TextTypedObservation),
    Incomplete {
        consumed: usize,
        source_site: SequenceModuleSite,
        diagnostic: String,
    },
}
#[derive(Clone, Debug)]
pub struct OwnO0TypedTextHistory {
    schedule: Vec<A>,
    outcome: OwnO0TypedTextOutcome,
}
impl OwnO0TypedTextHistory {
    pub fn schedule(&self) -> &[A] {
        &self.schedule
    }

    pub fn outcome(&self) -> &OwnO0TypedTextOutcome {
        &self.outcome
    }
}

/// Data-only, proof-bound finite-model report. No path, retained image,
/// artifact/execution token. Independent Text-only runtime relocation and
/// initializer correspondence, not general runtime correctness. No append,
/// loans or arbitrary text source.
#[derive(Debug)]
pub struct OwnO0TypedTextModelReport<'p> {
    proof: &'p PreparedComposedTextMachineLayout<'p>,
    growth_bound: usize,
    histories: Vec<OwnO0TypedTextHistory>,
    statuses: BTreeSet<u8>,
    normal_status: u8,
    runtime: OwnO0TypedTextRuntimeCorrespondence,
}

impl OwnO0TypedTextModelReport<'_> {
    pub fn check_binding(
        &self,
        proof: &PreparedComposedTextMachineLayout<'_>,
    ) -> Result<(), OwnO0Error> {
        if !std::ptr::eq(self.proof, proof) {
            return Err(OwnO0Error::BindingRejected(err(
                "original prepared Text proof differs",
            )));
        }
        Ok(())
    }

    pub fn histories(&self) -> &[OwnO0TypedTextHistory] {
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

    pub fn checked_statuses(&self) -> &BTreeSet<u8> {
        &self.statuses
    }

    pub fn runtime_correspondence(&self) -> OwnO0TypedTextRuntimeCorrespondence {
        self.runtime
    }

    pub fn modeled_normal_status(&self) -> u8 {
        self.normal_status
    }
}

/// Original finite Text model only: String/byte-vector conversion, ownership
/// transfer and exact UTF8 acceptance/refusal. The original source catalogue,
/// max three growth choices and 64 byte capacity are unchanged. Uses the
/// independent source/byte/proof/decoded comparison, never fixture equality.
/// The caller cannot supply runtime bytes, schedules, paths, or an alternate
/// code producer. Runtime provenance remains compiler-owned (UTF8 on, bulk
/// off), with exact independent object-to-image relocation and data binding.
pub fn validate_experimental_own_typed_text_model<'p>(
    proof: &'p PreparedComposedTextMachineLayout<'p>,
) -> Result<OwnO0TypedTextModelReport<'p>, OwnO0Error> {
    compare::check_scope(proof.graph().verified_module().module())
        .map_err(OwnO0Error::RouteRejected)?;
    let growth_bound = proof.max_growth_responses();
    if proof.capacity_limit() != 64 || growth_bound > 3 {
        return Err(OwnO0Error::RouteRejected(err(
            "outside original Text-only bounds",
        )));
    }
    let abi =
        TypedResourceAbi::new(TypedProfile::Text(proof)).map_err(OwnO0Error::RouteRejected)?;
    let candidate = Candidate::build(&abi).map_err(OwnO0Error::RouteRejected)?;
    if candidate.kind() != Kind::Text {
        return Err(OwnO0Error::RouteRejected(err(
            "not original Text-only source profile",
        )));
    }
    candidate.check(&abi).map_err(OwnO0Error::BindingRejected)?;
    let runtime = crate::buffer_link::compile_buffer_runtime(true, false)
        .map_err(OwnO0Error::BindingRejected)?;
    candidate
        .validate_fixed_runtime(&runtime)
        .map_err(OwnO0Error::BindingRejected)?;
    let retained =
        Retained::link(candidate.object(), &runtime).map_err(OwnO0Error::BindingRejected)?;
    candidate
        .bind_text_report_image(&retained.bytes)
        .map_err(OwnO0Error::BindingRejected)?;
    let runtime_facts =
        bind_text_runtime(&runtime, &retained.bytes).map_err(OwnO0Error::BindingRejected)?;
    let desc = descriptor(&candidate).map_err(OwnO0Error::BindingRejected)?;
    if !desc.append_sites.is_empty() {
        return Err(OwnO0Error::BindingRejected(err(
            "Text acquired an append site",
        )));
    }
    let mut observations = Vec::new();
    let facts = compare::compare_all(proof, &desc.text, |schedule| {
        retained.check()?;
        let actual = model_closed_text_typed_elf(&retained.bytes, FUEL, &desc.text, schedule);
        retained.check()?;
        observations.push((schedule.to_vec(), actual.clone()));
        actual
    })
    .map_err(OwnO0Error::ModelRejected)?;
    retained.check().map_err(OwnO0Error::BindingRejected)?;
    candidate
        .validate_fixed_runtime(&runtime)
        .map_err(OwnO0Error::BindingRejected)?;
    candidate
        .bind_text_report_image(&retained.bytes)
        .map_err(OwnO0Error::BindingRejected)?;

    if bind_text_runtime(&runtime, &retained.bytes).map_err(OwnO0Error::BindingRejected)?
        != runtime_facts
    {
        return Err(OwnO0Error::BindingRejected(err(
            "Text runtime correspondence changed",
        )));
    }

    let mut histories = Vec::<OwnO0TypedTextHistory>::new();
    let mut statuses = BTreeSet::new();
    let (mut short_complete, mut short_exhausted) = (0, 0);
    for (schedule, actual) in observations {
        if schedule.len() > growth_bound || histories.iter().any(|h| h.schedule == schedule) {
            return Err(OwnO0Error::ModelRejected(err(
                "duplicate or oversized history",
            )));
        }
        // The shared unchanged compare_all has already checked exact full
        // source, byte, proof, decoded owner/call/UTF8 effects and prefix
        // continuation. Reconstruct the source site only for incomplete
        // history classification, never pretend a full partial x86 trace.
        let outcome = match actual {
            Ok(actual) => {
                statuses.insert(actual.elf.exit);
                if schedule.len() < growth_bound {
                    short_complete += 1;
                }
                OwnO0TypedTextOutcome::Returned(actual)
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
                OwnO0TypedTextOutcome::Incomplete {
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
        histories.push(OwnO0TypedTextHistory { schedule, outcome });
    }
    let report = OwnO0TypedTextModelReport {
        proof,
        growth_bound,
        histories,
        statuses,
        normal_status: facts.normal,
        runtime: runtime_facts,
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

#[cfg(test)]
mod tests {
    use super::*;
    use object_reader::{Object, ObjectSection, ObjectSymbol, read::elf::ElfFile64};
    use rable_logic::{
        prepare_composed_text_graph, prepare_composed_text_machine_layout, verify_sequence_module,
    };
    use rable_mir::owned_sequence as ir;

    #[test]
    fn exact_text_report_rejects_runtime_mode_and_changed_caller_startup_no_launch() {
        let source = ir::lower_module(
            &rable_syntax::parse(
                r#"
#[verified] fn main()->u8 effects [Alloc]
ensures{result==11 || result==57 || result==58}
{
 let mut v:Vec<u8>=vec_empty::<u8>();
 let ready:bool=vec_try_reserve(&mut v,2);
 if ready{}else{vec_drop(v);return 11;}
 let a:bool=vec_try_push(&mut v,195);
 let b:bool=vec_try_push(&mut v,169);
 match string_try_from_utf8(v){
  Result::<String,Vec<u8>>::Ok(t)=>{string_drop(t);return 57;},
  Result::<String,Vec<u8>>::Err(raw)=>{vec_drop(raw);return 58;},
 }
}
"#,
            )
            .unwrap(),
        )
        .unwrap();
        let verified = verify_sequence_module(&source).unwrap();
        let graph = prepare_composed_text_graph(&verified).unwrap();
        let proof = prepare_composed_text_machine_layout(&graph).unwrap();
        let abi = TypedResourceAbi::new(TypedProfile::Text(&proof)).unwrap();
        let candidate = Candidate::build(&abi).unwrap();
        let runtime = crate::buffer_link::compile_buffer_runtime(true, false).unwrap();
        candidate.validate_fixed_runtime(&runtime).unwrap();
        for (utf8, bulk) in [(false, false), (true, true)] {
            let other = crate::buffer_link::compile_buffer_runtime(utf8, bulk).unwrap();
            assert!(candidate.validate_fixed_runtime(&other).is_err());
        }
        let held = Retained::link(candidate.object(), &runtime).unwrap();
        candidate.bind_text_report_image(&held.bytes).unwrap();
        let image = ElfFile64::<object_reader::Endianness>::parse(&*held.bytes).unwrap();
        for name in ["_start", "rable_main"] {
            let s = image.symbols().find(|s| s.name() == Ok(name)).unwrap();
            let sec = image.section_by_index(s.section_index().unwrap()).unwrap();
            let off =
                usize::try_from(sec.file_range().unwrap().0 + s.address() - sec.address()).unwrap();
            let mut changed = held.bytes.clone();
            changed[off] ^= 1;
            assert!(candidate.bind_text_report_image(&changed).is_err());
        }
        held.check().unwrap();
        candidate.bind_text_report_image(&held.bytes).unwrap();
    }
}
