//! Opt-in finite TextAppend linked model, with the original sealed Append
//! proof, exactly checked caller/startup/exports and original independent
//! source/byte/proof/decoded history comparison. The compiler-owned
//! bulk+UTF8 runtime is bound to the same retained image before and after the
//! histories, including all exported text relocations, UTF8 tables and STATE.
//! Separate immutable model-data artifact; no publication, execution or fallback.
use super::{
    experimental::OwnO0Error,
    typed_resource_abi::{TypedProfile, TypedResourceAbi},
    typed_text_actual_validate::descriptor,
    typed_text_loan_emit::Kind,
    typed_text_loan_reloc::Candidate,
    typed_text_runtime_binding::bind_append_runtime,
    typed_vector_retained::{ClosedTypedReadback, FUEL, Retained},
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

struct CheckedAppend<'p> {
    report: OwnO0TypedAppendModelReport<'p>,
    runtime: Vec<u8>,
    held: Retained,
}

// Original finite Append model only: all admitted stored Append sites,
// original K<=3 and 64 byte bound, source/owner/effect proofs (whole-owner loans excluded),
// independent source/byte/proof/decoded histories. No fixed source equality,
// alternate runtime producer, path, artifact or execution token. The
// compiler-owned runtime uses the separately measured UTF8+bulk catalog,
// not the plain Text or File runtime. The image is not published.
fn checked_model_candidate<'p>(
    proof: &'p PreparedComposedTextAppendLayout<'p>,
) -> Result<CheckedAppend<'p>, OwnO0Error> {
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
    Ok(CheckedAppend {
        report,
        runtime,
        held: retained,
    })
}

/// Original finite Append proof/model report, no image or execution handle.
pub fn validate_experimental_own_typed_append_model<'p>(
    proof: &'p PreparedComposedTextAppendLayout<'p>,
) -> Result<OwnO0TypedAppendModelReport<'p>, OwnO0Error> {
    Ok(checked_model_candidate(proof)?.report)
}

/// Immutable whole linked model bytes from the same retained Append image
/// and exact complete and typed incomplete allocation histories. No path,
/// execution/publication, admission or alternate producer. The compiler-owned
/// Rust runtime is trusted; linked unwind rewriting is not proved.
pub struct OwnO0TypedAppendLinkedArtifact<'p> {
    proof: &'p PreparedComposedTextAppendLayout<'p>,
    runtime: Box<[u8]>,
    original_runtime: Box<[u8]>,
    bytes: Box<[u8]>,
    readback: Box<[u8]>,
    report: OwnO0TypedAppendModelReport<'p>,
    report_seal: OwnO0TypedAppendModelReport<'p>,
}
impl std::fmt::Debug for OwnO0TypedAppendLinkedArtifact<'_> {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        out.debug_struct("OwnO0TypedAppendLinkedArtifact")
            .field("byte_len", &self.bytes.len())
            .field("report", &self.report)
            .finish_non_exhaustive()
    }
}
impl<'p> OwnO0TypedAppendModelReport<'p> {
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

    fn same_evidence(&self, original: &OwnO0TypedAppendModelReport<'_>) -> bool {
        std::ptr::eq(self.proof, original.proof)
            && self.growth_bound == original.growth_bound
            && self.histories == original.histories
            && self.statuses == original.statuses
            && self.normal_status == original.normal_status
            && self.runtime == original.runtime
    }
}
impl OwnO0TypedAppendLinkedArtifact<'_> {
    /// Read-only whole image used by the independent original model gate.
    /// This is model data, not an executable admission or host token.
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub fn report(&self) -> &OwnO0TypedAppendModelReport<'_> {
        &self.report
    }

    /// Check exact original proof, whole runtime and image readback, and all
    /// complete or typed pending outcomes. Rebuild only the original caller
    /// metadata/object, bind exact caller/startup/runtime before and after the
    /// independently replayed full corpus on the same immutable bytes. Never
    /// relink, run a generated process, or accept an alternate producer.
    pub fn check_binding(
        &self,
        proof: &PreparedComposedTextAppendLayout<'_>,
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
                    "retained original TextAppend proof, schedule, whole image/runtime or full report differs",
                )));
            }
            compare::check_scope(proof.graph().verified_module().module())
                .map_err(OwnO0Error::BindingRejected)?;
            let abi = TypedResourceAbi::new(TypedProfile::TextAppend(proof))
                .map_err(OwnO0Error::BindingRejected)?;
            let candidate = Candidate::build(&abi).map_err(OwnO0Error::BindingRejected)?;
            if candidate.kind() != Kind::TextAppend {
                return Err(OwnO0Error::BindingRejected(err(
                    "not original TextAppend profile",
                )));
            }
            candidate.check(&abi).map_err(OwnO0Error::BindingRejected)?;
            // This binder uses only immutable internal bytes and never links.
            let bind = || -> Result<OwnO0TypedAppendRuntimeCorrespondence, OwnO0Error> {
                candidate
                    .validate_fixed_runtime(&self.runtime)
                    .map_err(OwnO0Error::BindingRejected)?;
                candidate
                    .bind_append_report_image(&self.bytes)
                    .map_err(OwnO0Error::BindingRejected)?;
                bind_append_runtime(&self.runtime, &self.bytes).map_err(OwnO0Error::BindingRejected)
            };
            let runtime = bind()?;
            if runtime != self.report.runtime {
                return Err(OwnO0Error::BindingRejected(err(
                    "retained TextAppend runtime differs from report",
                )));
            }
            let desc = descriptor(&candidate).map_err(OwnO0Error::BindingRejected)?;
            let replayed = collect_model_report(proof, &desc, runtime, |schedule| {
                model_closed_text_append_elf(&self.bytes, FUEL, &desc, schedule)
            })?;
            if bind()? != runtime || !self.report.same_evidence(&replayed) {
                return Err(OwnO0Error::BindingRejected(err(
                    "exact retained TextAppend report differs from independently replayed full and typed incomplete histories",
                )));
            }
            Ok(())
        };
        // Any divergence during artifact rechecking is a binding rejection,
        // even if the replay's internal source/model gate reports its cause.
        check().map_err(|why| match why {
            OwnO0Error::BindingRejected(_) => why,
            other => {
                OwnO0Error::BindingRejected(err(&format!("TextAppend artifact replay: {other:?}")))
            }
        })
    }
}

/// Return immutable whole model data from the same complete original TextAppend
/// candidate. Independently read back the held regular image, verify its
/// bytes and close/remove private temporary storage before returning.
/// No user path, externally supplied evidence or execution/publication.
pub fn compile_experimental_own_typed_append_linked<'p>(
    proof: &'p PreparedComposedTextAppendLayout<'p>,
) -> Result<OwnO0TypedAppendLinkedArtifact<'p>, OwnO0Error> {
    let CheckedAppend {
        report,
        runtime,
        held,
    } = checked_model_candidate(proof)?;
    let ClosedTypedReadback { bytes, readback } = held
        .readback_and_close()
        .map_err(OwnO0Error::BindingRejected)?;
    let runtime = runtime.into_boxed_slice();
    let artifact = OwnO0TypedAppendLinkedArtifact {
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

#[cfg(test)]
mod artifact_tests {
    use super::*;
    use object_reader::{Object, ObjectSection, ObjectSymbol, SymbolKind, read::elf::ElfFile64};
    use rable_logic::{
        prepare_composed_text_append_layout, prepare_composed_text_graph, verify_sequence_module,
    };
    use rable_mir::owned_sequence as ir;

    #[test]
    fn exact_typed_append_linked_artifact_rejects_detached_and_changed_evidence_no_launch() {
        let (source, normal) = crate::typed_sequence_kernel::own_append_sources()[0];
        let p = |text: &str| {
            verify_sequence_module(&ir::lower_module(&rable_syntax::parse(text).unwrap()).unwrap())
                .unwrap()
        };
        let verified = p(source);
        let other_verified = p(&source.replace(",128)", ",129)"));
        let graph = prepare_composed_text_graph(&verified).unwrap();
        let other_graph = prepare_composed_text_graph(&other_verified).unwrap();
        let proof = prepare_composed_text_append_layout(&graph).unwrap();
        let duplicate = prepare_composed_text_append_layout(&graph).unwrap();
        let other_proof = prepare_composed_text_append_layout(&other_graph).unwrap();
        let mut a = compile_experimental_own_typed_append_linked(&proof).unwrap();
        let other = compile_experimental_own_typed_append_linked(&other_proof).unwrap();
        assert_eq!(a.report.checked_statuses(), other.report.checked_statuses());
        assert_eq!(a.report.modeled_normal_status(), normal);
        assert_eq!(a.report.history_counts(), (8, 7));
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
            (true, false, false, false),
            (false, true, false, false),
            (true, true, true, false),
            (true, true, true, true),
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
            offset(&a.bytes, "rable_buffer_append_from") + 0x2b,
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
        pairs.push((
            offset(&a.runtime, "rable_buffer_append_from") + 0x2a,
            offset(&a.bytes, "rable_buffer_append_from") + 0x2a,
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
                .find(|h| h.schedule == [A::Available; 3])
                .unwrap();
            let OwnO0TypedAppendOutcome::Returned(actual) = &mut h.outcome else {
                panic!("missing full Append result")
            };
            assert_eq!(actual.text.elf.exit, normal);
            let append = actual.appends.first_mut().unwrap();
            let id = append.source.id;
            append.after.iter_mut().find(|h| h.id == id).unwrap().bytes[0] ^= 1;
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
            let OwnO0TypedAppendOutcome::Incomplete { source_site, .. } = &mut h.outcome else {
                panic!("missing incomplete Append outcome")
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
            let OwnO0TypedAppendOutcome::Incomplete {
                consumed,
                diagnostic,
                ..
            } = &mut h.outcome
            else {
                panic!("missing incomplete Append outcome")
            };
            *consumed += 1;
            diagnostic.push_str(" substituted");
        }
        assert!(
            matches!(a.check_binding(&proof),Err(OwnO0Error::BindingRejected(s)) if s.contains("independently replayed"))
        );
        a.report = original.sealed_copy();
        a.report_seal = original.sealed_copy();
        // Paired order substitution keeps the same inventory and status set,
        // but cannot change the measured chronological replay.
        for report in [&mut a.report, &mut a.report_seal] {
            report.histories.swap(0, 1);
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

    #[test]
    fn exact_typed_append_linked_artifact_replays_all_original_histories_no_launch() {
        let mut total = 0;
        for (source, normal) in crate::typed_sequence_kernel::own_append_sources() {
            let ir = ir::lower_module(&rable_syntax::parse(source).unwrap()).unwrap();
            let verification = verify_sequence_module(&ir).unwrap();
            let graph = prepare_composed_text_graph(&verification).unwrap();
            let proof = prepare_composed_text_append_layout(&graph).unwrap();
            let artifact = compile_experimental_own_typed_append_linked(&proof).unwrap();
            artifact.check_binding(&proof).unwrap();
            let report = artifact.report();
            assert_eq!(report.history_counts(), (8, 7));
            assert_eq!(report.modeled_normal_status(), normal);
            assert_eq!(report.histories().len(), 15);
            total += report.histories().len();
        }
        assert_eq!(total, 45);
    }
}
