//! Opt-in linked Text-only model report for the original sealed source
//! graph. Caller body/calls, startup, loader-visible RX symbol extents,
//! runtime relocations, STATE and all three Text-only UTF8 table roles
//! are independently bound on the same retained image. Nonexecuted unwind
//! metadata is not a full CIE/FDE rewrite or Rust compiler correctness proof.
//! Immutable linked model data is separate from report-only evidence;
//! neither route has publication/native authority.
use super::{
    experimental::OwnO0Error,
    typed_resource_abi::{TypedProfile, TypedResourceAbi},
    typed_text_actual_validate::descriptor,
    typed_text_loan_emit::Kind,
    typed_text_loan_reloc::Candidate,
    typed_text_runtime_binding::{OwnO0TypedTextRuntimeCorrespondence, bind_text_runtime},
    typed_vector_retained::{ClosedTypedReadback, FUEL, Retained},
};
use crate::composed_text_model::{
    compare::{self, History},
    differential::exhausted,
};
use rable_logic::{PreparedComposedTextMachineLayout, SequenceModuleSite};
use rable_semantics::{
    ResourceFixtureAllocation as A, TextTypedFixturePlan, TextTypedObservation,
    model_closed_text_typed_elf,
};
use std::collections::BTreeSet;

fn err(reason: &str) -> String {
    format!("own O0 generic Text model report: {reason}")
}

/// A completed independently compared decoded observation or a typed
/// missing-response outcome. The latter reports the source exhaustion site
/// and exact consumed policy, not a decoded partial machine trace.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum OwnO0TypedTextOutcome {
    Returned(TextTypedObservation),
    Incomplete {
        consumed: usize,
        source_site: SequenceModuleSite,
        diagnostic: String,
    },
}
#[derive(Clone, Debug, Eq, PartialEq)]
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

struct CheckedText<'p> {
    report: OwnO0TypedTextModelReport<'p>,
    runtime: Vec<u8>,
    held: Retained,
}

// The only retained-link source/caller/effect/decoded gate; shared by the
// existing report endpoint and the separate immutable model-data endpoint.
fn checked_model_candidate<'p>(
    proof: &'p PreparedComposedTextMachineLayout<'p>,
) -> Result<CheckedText<'p>, OwnO0Error> {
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
    let report = collect_model_report(proof, &desc.text, runtime_facts, |schedule| {
        retained.check()?;
        let actual = model_closed_text_typed_elf(&retained.bytes, FUEL, &desc.text, schedule);
        retained.check()?;
        actual
    })?;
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

    Ok(CheckedText {
        report,
        runtime,
        held: retained,
    })
}
fn collect_model_report<'p>(
    proof: &'p PreparedComposedTextMachineLayout<'p>,
    desc: &TextTypedFixturePlan,
    runtime_facts: OwnO0TypedTextRuntimeCorrespondence,
    mut observe: impl FnMut(&[A]) -> Result<TextTypedObservation, String>,
) -> Result<OwnO0TypedTextModelReport<'p>, OwnO0Error> {
    let growth_bound = proof.max_growth_responses();
    let mut observations = Vec::new();
    let facts = compare::compare_all(proof, desc, |schedule| {
        let actual = observe(schedule);
        observations.push((schedule.to_vec(), actual.clone()));
        actual
    })
    .map_err(OwnO0Error::ModelRejected)?;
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
    Ok(checked_model_candidate(proof)?.report)
}

/// Immutable linked model data for one original sealed Text-only graph and
/// its full bounded allocation-schedule inventory. The same compiler-owned
/// runtime and source/decoded gate as the report are used. No path, generated
/// execution/publication method, NativeReady marker or alternate runtime
/// producer is provided. Nonexecuted unwind metadata is not a full CIE/FDE
/// rewrite certificate and the compiler-owned Rust runtime remains trusted.
pub struct OwnO0TypedTextLinkedArtifact<'p> {
    proof: &'p PreparedComposedTextMachineLayout<'p>,
    runtime: Box<[u8]>,
    original_runtime: Box<[u8]>,
    bytes: Box<[u8]>,
    readback: Box<[u8]>,
    report: OwnO0TypedTextModelReport<'p>,
    report_seal: OwnO0TypedTextModelReport<'p>,
}
impl std::fmt::Debug for OwnO0TypedTextLinkedArtifact<'_> {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        out.debug_struct("OwnO0TypedTextLinkedArtifact")
            .field("byte_len", &self.bytes.len())
            .field("report", &self.report)
            .finish_non_exhaustive()
    }
}
impl<'p> OwnO0TypedTextModelReport<'p> {
    fn sealed_copy(&self) -> Self {
        Self {
            proof: self.proof,
            growth_bound: self.growth_bound,
            histories: self.histories.clone(),
            statuses: self.statuses.clone(),
            normal_status: self.normal_status,
            runtime: self.runtime,
        }
    }

    fn same_evidence(&self, original: &OwnO0TypedTextModelReport<'_>) -> bool {
        std::ptr::eq(self.proof, original.proof)
            && self.growth_bound == original.growth_bound
            && self.histories == original.histories
            && self.statuses == original.statuses
            && self.normal_status == original.normal_status
            && self.runtime == original.runtime
    }
}
impl OwnO0TypedTextLinkedArtifact<'_> {
    /// Read-only whole image used by the independent original model gate.
    /// This is model data, not an executable admission or host token.
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub fn report(&self) -> &OwnO0TypedTextModelReport<'_> {
        &self.report
    }

    /// Check exact original proof, whole runtime and image readback, and all
    /// complete or typed pending outcomes. Rebuild only the original caller
    /// metadata/object, bind exact caller/startup/runtime before and after the
    /// independently replayed full corpus on the same immutable bytes. Never
    /// relink, run a generated process, or accept an alternate producer.
    pub fn check_binding(
        &self,
        proof: &PreparedComposedTextMachineLayout<'_>,
    ) -> Result<(), OwnO0Error> {
        self.report.check_binding(proof)?;
        let check = || -> Result<(), OwnO0Error> {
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
                return Err(OwnO0Error::BindingRejected(err(
                    "retained original Text proof, schedule, whole image/runtime or full report differs",
                )));
            }
            compare::check_scope(proof.graph().verified_module().module())
                .map_err(OwnO0Error::BindingRejected)?;
            let abi = TypedResourceAbi::new(TypedProfile::Text(proof))
                .map_err(OwnO0Error::BindingRejected)?;
            let candidate = Candidate::build(&abi).map_err(OwnO0Error::BindingRejected)?;
            if candidate.kind() != Kind::Text {
                return Err(OwnO0Error::BindingRejected(err(
                    "not original Text-only profile",
                )));
            }
            candidate.check(&abi).map_err(OwnO0Error::BindingRejected)?;
            // This binder uses only immutable internal bytes and never links.
            let bind = || -> Result<OwnO0TypedTextRuntimeCorrespondence, OwnO0Error> {
                candidate
                    .validate_fixed_runtime(&self.runtime)
                    .map_err(OwnO0Error::BindingRejected)?;
                candidate
                    .bind_text_report_image(&self.bytes)
                    .map_err(OwnO0Error::BindingRejected)?;
                bind_text_runtime(&self.runtime, &self.bytes).map_err(OwnO0Error::BindingRejected)
            };
            let runtime = bind()?;
            if runtime != self.report.runtime {
                return Err(OwnO0Error::BindingRejected(err(
                    "retained Text runtime differs from report",
                )));
            }
            let desc = descriptor(&candidate).map_err(OwnO0Error::BindingRejected)?;
            if !desc.append_sites.is_empty() {
                return Err(OwnO0Error::BindingRejected(err(
                    "Text acquired an append site",
                )));
            }
            let replayed = collect_model_report(proof, &desc.text, runtime, |schedule| {
                model_closed_text_typed_elf(&self.bytes, FUEL, &desc.text, schedule)
            })?;
            if bind()? != runtime || !self.report.same_evidence(&replayed) {
                return Err(OwnO0Error::BindingRejected(err(
                    "exact retained Text report differs from independently replayed full and typed incomplete histories",
                )));
            }
            Ok(())
        };
        // Any divergence during artifact rechecking is a binding rejection,
        // even if the replay's internal source/model gate reports its cause.
        check().map_err(|why| match why {
            OwnO0Error::BindingRejected(_) => why,
            other => OwnO0Error::BindingRejected(err(&format!("Text artifact replay: {other:?}"))),
        })
    }
}

/// Return immutable whole model data from the same complete original Text
/// candidate. Independently read back the held regular image, verify its
/// bytes and close/remove private temporary storage before returning.
/// No user path, externally supplied evidence or execution/publication.
pub fn compile_experimental_own_typed_text_linked<'p>(
    proof: &'p PreparedComposedTextMachineLayout<'p>,
) -> Result<OwnO0TypedTextLinkedArtifact<'p>, OwnO0Error> {
    let CheckedText {
        report,
        runtime,
        held,
    } = checked_model_candidate(proof)?;
    let ClosedTypedReadback { bytes, readback } = held
        .readback_and_close()
        .map_err(OwnO0Error::BindingRejected)?;
    let runtime = runtime.into_boxed_slice();
    let artifact = OwnO0TypedTextLinkedArtifact {
        proof,
        original_runtime: runtime.clone(),
        runtime,
        bytes,
        readback,
        report_seal: report.sealed_copy(),
        report,
    };
    artifact.check_binding(proof)?;
    Ok(artifact)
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

#[cfg(test)]
mod artifact_tests {
    use super::*;
    use object_reader::{Object, ObjectSection, ObjectSymbol, SymbolKind, read::elf::ElfFile64};
    use rable_logic::{
        prepare_composed_text_graph, prepare_composed_text_machine_layout, verify_sequence_module,
    };
    use rable_mir::owned_sequence as ir;
    use rable_semantics::TextTypedEvent;

    #[test]
    fn exact_typed_text_linked_artifact_rejects_detached_and_changed_evidence_no_launch() {
        let source = r#"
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
"#;
        let p = |text: &str| {
            verify_sequence_module(&ir::lower_module(&rable_syntax::parse(text).unwrap()).unwrap())
                .unwrap()
        };
        let verified = p(source);
        let other_verified = p(&source.replace("195", "194").replace("169", "161"));
        let graph = prepare_composed_text_graph(&verified).unwrap();
        let other_graph = prepare_composed_text_graph(&other_verified).unwrap();
        let proof = prepare_composed_text_machine_layout(&graph).unwrap();
        let duplicate = prepare_composed_text_machine_layout(&graph).unwrap();
        let other_proof = prepare_composed_text_machine_layout(&other_graph).unwrap();
        let mut a = compile_experimental_own_typed_text_linked(&proof).unwrap();
        let other = compile_experimental_own_typed_text_linked(&other_proof).unwrap();
        assert_eq!(a.report.checked_statuses(), other.report.checked_statuses());
        assert_ne!(a.bytes(), other.bytes());
        a.check_binding(&proof).unwrap();
        assert!(a.check_binding(&duplicate).is_err());
        assert!(a.check_binding(&other_proof).is_err());

        let offset = |raw: &[u8], name: &str| {
            let f = ElfFile64::<object_reader::Endianness>::parse(raw).unwrap();
            let sym = f.symbols().find(|s| s.name() == Ok(name)).unwrap();
            let sec = f.section_by_index(sym.section_index().unwrap()).unwrap();
            usize::try_from(sec.file_range().unwrap().0 + sym.address() - sec.address()).unwrap()
        };
        let section_offset = |raw: &[u8], name: &str| {
            let f = ElfFile64::<object_reader::Endianness>::parse(raw).unwrap();
            f.section_by_name(name).unwrap().file_range().unwrap().0 as usize
        };
        let state_name = {
            let f = ElfFile64::<object_reader::Endianness>::parse(&*a.runtime).unwrap();
            f.symbols()
                .find(|s| s.is_definition() && s.kind() == SymbolKind::Data)
                .unwrap()
                .name()
                .unwrap()
                .to_owned()
        };
        // Wrong compiler-owned runtime mode cannot enter even if both copies
        // agree. The tests only compare isolated bytes, never execute them.
        for (utf8, bulk, file, path) in [
            (false, false, false, false),
            (true, true, false, false),
            (true, false, true, false),
            (false, false, true, true),
        ] {
            let runtime = crate::buffer_link::compile_buffer_runtime_config(utf8, bulk, file, path)
                .unwrap()
                .into_boxed_slice();
            let old = std::mem::replace(&mut a.runtime, runtime.clone());
            let seal = std::mem::replace(&mut a.original_runtime, runtime);
            assert!(a.check_binding(&proof).is_err());
            a.runtime = old;
            a.original_runtime = seal;
        }
        // Whole-image and whole-runtime seals.
        a.bytes[0] ^= 1;
        assert!(a.check_binding(&proof).is_err());
        a.bytes[0] ^= 1;
        a.runtime[0] ^= 1;
        assert!(a.check_binding(&proof).is_err());
        a.runtime[0] ^= 1;

        for at in [
            offset(&a.bytes, "rable_main"),
            offset(&a.bytes, "_start") + 1,
            offset(&a.bytes, "rable_buffer_utf8_valid") + 0x178,
            offset(&a.bytes, "rable_buffer_write"),
        ] {
            a.bytes[at] ^= 1;
            a.readback[at] ^= 1;
            assert!(a.check_binding(&proof).is_err());
            a.bytes[at] ^= 1;
            a.readback[at] ^= 1;
        }

        // Even paired mutations of both original runtime copies and both
        // linked image copies cannot evade the independently measured
        // STATE/table/context catalog.
        let original_state = offset(&a.runtime, &state_name);
        let linked_state = offset(&a.bytes, &state_name);
        let linked_ro = section_offset(&a.bytes, ".rodata");
        let mut pairs = vec![(original_state + 512, linked_state + 512)];
        for (i, name) in [
            ".rodata..Lswitch.table.rable_buffer_utf8_valid",
            ".rodata..Lswitch.table.rable_buffer_utf8_valid.1",
            ".rodata..Lswitch.table.rable_buffer_utf8_valid.2",
        ]
        .iter()
        .enumerate()
        {
            pairs.push((section_offset(&a.runtime, name), linked_ro + i * 21));
        }
        pairs.push((
            offset(&a.runtime, "rable_buffer_utf8_valid") + 0x175,
            offset(&a.bytes, "rable_buffer_utf8_valid") + 0x175,
        ));
        for (original, linked) in pairs {
            a.runtime[original] ^= 1;
            a.original_runtime[original] ^= 1;
            a.bytes[linked] ^= 1;
            a.readback[linked] ^= 1;
            assert!(a.check_binding(&proof).is_err());
            a.runtime[original] ^= 1;
            a.original_runtime[original] ^= 1;
            a.bytes[linked] ^= 1;
            a.readback[linked] ^= 1;
        }

        let original = a.report.sealed_copy();
        // Substitute a foreign proof-bound report, then both copies. Even
        // replacing all private proof pointers with another admitted same
        // result source cannot authorize the original caller bytes.
        a.report = other.report.sealed_copy();
        assert!(a.check_binding(&proof).is_err());
        a.report_seal = other.report.sealed_copy();
        assert!(a.check_binding(&other_proof).is_err());
        a.proof = &other_proof;
        assert!(a.check_binding(&other_proof).is_err());
        a.proof = &proof;
        a.report = original.sealed_copy();
        a.report_seal = original.sealed_copy();

        // Compare both mutated evidence copies against independent replay on
        // the same immutable bytes; unchanged status alone is not evidence.
        for report in [&mut a.report, &mut a.report_seal] {
            let h = report
                .histories
                .iter_mut()
                .find(|h| h.schedule == [A::Available])
                .unwrap();
            let OwnO0TypedTextOutcome::Returned(actual) = &mut h.outcome else {
                panic!("missing full Text result")
            };
            let v = actual
                .events
                .iter_mut()
                .find_map(|e| {
                    if let TextTypedEvent::Utf8(v) = e {
                        Some(v)
                    } else {
                        None
                    }
                })
                .unwrap();
            v.result ^= 1;
        }
        assert!(
            matches!(a.check_binding(&proof),Err(OwnO0Error::BindingRejected(s)) if s.contains("independently replayed"))
        );
        a.report = original.sealed_copy();
        a.report_seal = original.sealed_copy();
        for report in [&mut a.report, &mut a.report_seal] {
            let h = report
                .histories
                .iter_mut()
                .find(|h| h.schedule.is_empty())
                .unwrap();
            let OwnO0TypedTextOutcome::Incomplete { source_site, .. } = &mut h.outcome else {
                panic!("missing incomplete Text outcome")
            };
            source_site.activation += 1;
        }
        assert!(
            matches!(a.check_binding(&proof),Err(OwnO0Error::BindingRejected(s)) if s.contains("independently replayed"))
        );
        a.report = original.sealed_copy();
        a.report_seal = original.sealed_copy();
        for report in [&mut a.report, &mut a.report_seal] {
            let h = report
                .histories
                .iter_mut()
                .find(|h| h.schedule.is_empty())
                .unwrap();
            let OwnO0TypedTextOutcome::Incomplete {
                consumed,
                diagnostic,
                ..
            } = &mut h.outcome
            else {
                panic!("missing incomplete Text outcome")
            };
            *consumed += 1;
            diagnostic.push_str(" substituted");
        }
        assert!(
            matches!(a.check_binding(&proof),Err(OwnO0Error::BindingRejected(s)) if s.contains("independently replayed"))
        );
        a.report = original.sealed_copy();
        a.report_seal = original.sealed_copy();
        a.report.runtime.relative_text += 1;
        a.report_seal.runtime.relative_text += 1;
        assert!(a.check_binding(&proof).is_err());
        a.report = original.sealed_copy();
        a.report_seal = original;
        a.check_binding(&proof).unwrap();
    }
}
