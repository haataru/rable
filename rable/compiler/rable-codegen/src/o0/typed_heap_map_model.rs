//! Explicit original-proof typed HeapMap8 finite linked-model report.
//! Actual caller, startup, tier/mode and each complete or incomplete
//! observation are checked on one private retained image. The measured
//! compiler-owned Map runtime text/relocation, STATE initializer and loader
//! mapping correspondence are checked before and after the histories.
//! Immutable model data may be retained after closing the private inode;
//! neither route grants NativeReady, publication path or fallback.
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
    fn report_seal(&self) -> Self {
        Self {
            proof: self.proof,
            reserve_bound: self.reserve_bound,
            histories: self.histories.clone(),
            full: self.full,
            short_complete: self.short_complete,
            short_incomplete: self.short_incomplete,
            normal: self.normal,
            statuses: self.statuses.clone(),
            runtime: self.runtime,
        }
    }

    fn same_report(&self, other: &OwnO0TypedHeapMapModelReport<'_>) -> bool {
        std::ptr::eq(self.proof, other.proof)
            && self.reserve_bound == other.reserve_bound
            && self.full == other.full
            && self.short_complete == other.short_complete
            && self.short_incomplete == other.short_incomplete
            && self.normal == other.normal
            && self.statuses == other.statuses
            && self.runtime == other.runtime
            && self.histories.len() == other.histories.len()
            && self
                .histories
                .iter()
                .zip(&other.histories)
                .all(|(a, b)| a.schedule == b.schedule && a.outcome == b.outcome)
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
    image: &[u8],
    proof: &'p VerifiedTypedHeapMap,
    runtime: RuntimeCorrespondence,
    mut check: impl FnMut() -> R<()>,
) -> R<OwnO0TypedHeapMapModelReport<'p>> {
    check()?;
    let graph = proof.graph();
    if !matches!(candidate.proof(), Proof::Typed(p) if std::ptr::eq(p, proof)) {
        return Err(err("original typed Map caller proof differs"));
    }
    let plan = candidate.bind_linked_image(image)?;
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
            model_closed_heap_map_elf_tier_checked(image, FUEL, plan, &[], wrong),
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
        check()?;
        let schedule = responses
            .iter()
            .map(|r| match r {
                Available => A::Available,
                Denied => A::Denied,
            })
            .collect::<Vec<_>>();
        let actual = model_closed_heap_map_elf_tier_checked(
            image,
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
        check()?;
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
    check()?;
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

struct CheckedCandidate<'p> {
    candidate: WideMapObject<'p>,
    runtime: Vec<u8>,
    held: Retained,
    report: OwnO0TypedHeapMapModelReport<'p>,
}

fn checked_model_candidate<'p>(
    proof: &'p VerifiedTypedHeapMap,
    route: OwnO0HeapObjectRoute,
) -> Result<CheckedCandidate<'p>, OwnO0Error> {
    checked_model_candidate_in(proof, route, None)
}

fn checked_model_candidate_in<'p>(
    proof: &'p VerifiedTypedHeapMap,
    route: OwnO0HeapObjectRoute,
    parent: Option<&std::path::Path>,
) -> Result<CheckedCandidate<'p>, OwnO0Error> {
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
    let retained = match parent {
        Some(parent) => Retained::link_in(&candidate, &runtime, Some(parent)),
        None => Retained::link(&candidate, &runtime),
    }
    .map_err(OwnO0Error::BindingRejected)?;
    let runtime_facts =
        bind_typed_map_runtime(&runtime, &retained.bytes).map_err(OwnO0Error::BindingRejected)?;
    let report = observe(&candidate, &retained.bytes, proof, runtime_facts, || {
        retained.check()
    })
    .map_err(OwnO0Error::ModelRejected)?;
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
    retained.check().map_err(OwnO0Error::BindingRejected)?;
    report.check_binding(proof, route)?;
    Ok(CheckedCandidate {
        candidate,
        runtime,
        held: retained,
        report,
    })
}

/// Original Build path, distinct from the immutable model-data API. The
/// source-bound candidate is linked once on the final destination filesystem.
#[cfg(feature = "own-o0-heap-map-profile")]
pub(super) fn publish_typed_heap_map_profile<T>(
    proof: &VerifiedTypedHeapMap,
    output: &std::path::Path,
    summary: impl FnOnce(&OwnO0TypedHeapMapModelReport<'_>) -> Result<T, String>,
) -> Result<T, String> {
    let parent = output.parent().ok_or("typed map output parent absent")?;
    let route = OwnO0HeapObjectRoute::TypedMap;
    let CheckedCandidate {
        candidate,
        runtime,
        held,
        report,
    } = checked_model_candidate_in(proof, route, Some(parent)).map_err(|why| why.to_string())?;
    let result = summary(&report)?;
    report
        .check_binding(proof, route)
        .map_err(|why| why.to_string())?;
    candidate.check(Proof::Typed(proof))?;
    let correspondence = bind_typed_map_runtime(&runtime, &held.bytes)?;
    let observed = observe(&candidate, &held.bytes, proof, correspondence, || {
        held.check()
    })?;
    if !observed.same_report(&report)
        || bind_typed_map_runtime(&runtime, &held.bytes)? != correspondence
    {
        return Err(err("original typed Map profile replay differs"));
    }
    held.publish_profile(output)?;
    Ok(result)
}

/// Explicit finite linked-model route for the original sealed typed Map8
/// graph. Source operation, table capacity, owner and response budgets are
/// the existing profile. No fixed source equality, allocation override,
/// external runtime/bytes/path, or hidden legacy/Set/larger-tier fallback.
pub fn validate_experimental_own_typed_heap_map(
    proof: &VerifiedTypedHeapMap,
    route: OwnO0HeapObjectRoute,
) -> Result<OwnO0TypedHeapMapModelReport<'_>, OwnO0Error> {
    let checked = checked_model_candidate(proof, route)?;
    checked.held.finish().map_err(OwnO0Error::BindingRejected)?;
    Ok(checked.report)
}

/// Immutable exact linked Map8 model bytes and the original sealed proof
/// report. The original source-bound caller object, compiler-owned measured
/// runtime and full independent image readback remain retained as data. No
/// filesystem path, executable mode, NativeReady marker or fallback.
pub struct OwnO0TypedHeapMapLinkedArtifact<'p> {
    candidate: WideMapObject<'p>,
    runtime: Box<[u8]>,
    bytes: Box<[u8]>,
    readback: Box<[u8]>,
    report: OwnO0TypedHeapMapModelReport<'p>,
    report_seal: OwnO0TypedHeapMapModelReport<'p>,
}
impl std::fmt::Debug for OwnO0TypedHeapMapLinkedArtifact<'_> {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        out.debug_struct("OwnO0TypedHeapMapLinkedArtifact")
            .field("byte_len", &self.bytes.len())
            .field("runtime", &self.report.runtime)
            .field("history_counts", &self.report.history_counts())
            .finish_non_exhaustive()
    }
}
impl<'p> OwnO0TypedHeapMapLinkedArtifact<'p> {
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub fn report(&self) -> &OwnO0TypedHeapMapModelReport<'p> {
        &self.report
    }

    /// Recheck exact original source/object/caller and measured runtime
    /// correspondence and replay every independent full, short-complete
    /// and precise missing-response history on THESE immutable bytes.
    /// No relink, private file, external bytes or new execution authority.
    pub fn check_binding(
        &self,
        proof: &VerifiedTypedHeapMap,
        route: OwnO0HeapObjectRoute,
    ) -> Result<(), OwnO0Error> {
        self.report.check_binding(proof, route)?;
        let check = || -> R<()> {
            if self.bytes != self.readback || !self.report.same_report(&self.report_seal) {
                return Err(err(
                    "retained original map image/readback or report seal differs",
                ));
            }
            self.candidate.check(Proof::Typed(proof))?;
            let runtime = bind_typed_map_runtime(&self.runtime, &self.bytes)?;
            if runtime != self.report.runtime {
                return Err(err("retained measured Map8 runtime correspondence differs"));
            }
            // The held inode was closed after the original validated
            // model/readback. Replay from the immutable, equal image copy:
            // no relinking or source-independent model substitute.
            let replay = observe(&self.candidate, &self.bytes, proof, runtime, || Ok(()))?;
            if !self.report.same_report(&replay)
                || bind_typed_map_runtime(&self.runtime, &self.bytes)? != runtime
            {
                return Err(err(
                    "retained complete/incomplete Map8 model replay differs",
                ));
            }
            self.candidate.bind_linked_image(&self.bytes)?;
            Ok(())
        };
        check().map_err(OwnO0Error::BindingRejected)
    }
}

/// Return owned read-only model data only after the actual retained linked
/// image passes every original proof-bound finite history, including exact
/// missing responses and completed short histories. The private 0400 inode
/// is reread, closed and destroyed before returning this artifact.
pub fn compile_experimental_own_typed_heap_map_linked<'p>(
    proof: &'p VerifiedTypedHeapMap,
    route: OwnO0HeapObjectRoute,
) -> Result<OwnO0TypedHeapMapLinkedArtifact<'p>, OwnO0Error> {
    let CheckedCandidate {
        candidate,
        runtime,
        held,
        report,
    } = checked_model_candidate(proof, route)?;
    let (bytes, readback) = held.finish_image().map_err(OwnO0Error::BindingRejected)?;
    let artifact = OwnO0TypedHeapMapLinkedArtifact {
        candidate,
        runtime: runtime.into_boxed_slice(),
        bytes: bytes.into_boxed_slice(),
        readback: readback.into_boxed_slice(),
        report_seal: report.report_seal(),
        report,
    };
    artifact.check_binding(proof, route)?;
    Ok(artifact)
}

#[cfg(test)]
mod tests {
    use super::*;
    use object_reader::{Object, ObjectSection, ObjectSymbol, read::elf::ElfFile64};
    type Elf<'a> = ElfFile64<'a, object_reader::Endianness>;

    fn offset(file: &Elf<'_>, name: &str) -> usize {
        let s = file.symbols().find(|s| s.name() == Ok(name)).unwrap();
        let sec = file.section_by_index(s.section_index().unwrap()).unwrap();
        usize::try_from(sec.file_range().unwrap().0 + s.address() - sec.address()).unwrap()
    }
    fn rela_at(file: &Elf<'_>, name: &str, field: u64) -> usize {
        let sec = file.section_by_name(name).unwrap();
        let base = usize::try_from(sec.file_range().unwrap().0).unwrap();
        let (rows, remainder) = sec.data().unwrap().as_chunks::<24>();
        assert!(remainder.is_empty());
        let row = rows
            .iter()
            .position(|r| u64::from_le_bytes(r[..8].try_into().unwrap()) == field)
            .unwrap();
        base + row * 24
    }

    #[test]
    fn linked_typed_map_artifact_rechecks_proof_runtime_and_all_report_histories_no_launch() {
        // Distinct bounded source also admits a real short completion:
        // the second reserve consumes no reply when the first succeeded.
        let src = include_str!("../../tests/fixtures/public_typed_heap_map_status.rb")
            .replace(
                "let r:MapReserveResult = map_try_reserve(&mut m,2);",
                "let r:MapReserveResult = map_try_reserve(&mut m,2); let retry:MapReserveResult = map_try_reserve(&mut m,2);"
            );
        let p = heap_map_proof::verify_typed(&src).unwrap();
        let detached = heap_map_proof::verify_typed(&src).unwrap();
        let route = OwnO0HeapObjectRoute::TypedMap;
        let mut a = compile_experimental_own_typed_heap_map_linked(&p, route).unwrap();
        let rejects = |a: &OwnO0TypedHeapMapLinkedArtifact<'_>| {
            assert!(matches!(
                a.check_binding(&p, route),
                Err(OwnO0Error::BindingRejected(_))
            ));
        };
        a.check_binding(&p, route).unwrap();
        assert_eq!(a.report().history_counts(), (4, 1, 2));
        assert!(a.check_binding(&detached, route).is_err());
        assert!(matches!(
            compile_experimental_own_typed_heap_map_linked(&p, OwnO0HeapObjectRoute::TypedSet),
            Err(OwnO0Error::RouteRejected(_))
        ));
        assert!(
            a.check_binding(&p, OwnO0HeapObjectRoute::LegacyMap)
                .is_err()
        );
        assert!(a.check_binding(&p, OwnO0HeapObjectRoute::TypedSet).is_err());
        a.bytes[0] ^= 1;
        rejects(&a);
        a.bytes[0] ^= 1;

        // Both whole-image/readback copies can agree on a bad mutation;
        // the sealed actual source caller, startup and measured runtime
        // correspondence must still reject it independently.
        let (caller, startup, runtime_code, state, original_code, original_state, addend) = {
            let f = Elf::parse(a.bytes.as_ref()).unwrap();
            let original = Elf::parse(a.runtime.as_ref()).unwrap();
            (
                offset(&f, "rable_main"),
                offset(&f, "_start"),
                offset(&f, "rable_map_create"),
                offset(&f, "rable_map_state"),
                offset(&original, "rable_map_create"),
                offset(&original, "rable_map_state"),
                rela_at(&original, ".rela.text.rable_map_create", 0x1a) + 16,
            )
        };
        let call = caller + a.candidate.emission().relocations()[0].opcode_offset + 1;
        for at in [caller, call, startup + 8, runtime_code + 3, state + 512] {
            a.bytes[at] ^= 1;
            a.readback[at] ^= 1;
            rejects(&a);
            a.bytes[at] ^= 1;
            a.readback[at] ^= 1;
        }
        // Paired original+linked context and initializer changes are not
        // allowed by the actual measured runtime mode even if both copies
        // of the linked bytes are corrupted to agree.
        for (original, linked) in [
            (original_code, runtime_code),
            (original_state + 512, state + 512),
        ] {
            a.runtime[original] ^= 1;
            a.bytes[linked] ^= 1;
            a.readback[linked] ^= 1;
            rejects(&a);
            a.runtime[original] ^= 1;
            a.bytes[linked] ^= 1;
            a.readback[linked] ^= 1;
        }
        // Alter one actual measured PC32 addend to the next otherwise
        // valid state slot and change its linked field in both copies.
        let original_addend = i64::from_le_bytes(a.runtime[addend..addend + 8].try_into().unwrap());
        let field = runtime_code + 0x1a;
        let original_field = u32::from_le_bytes(a.bytes[field..field + 4].try_into().unwrap());
        a.runtime[addend..addend + 8].copy_from_slice(&(original_addend + 32).to_le_bytes());
        let altered = original_field.wrapping_add(32).to_le_bytes();
        a.bytes[field..field + 4].copy_from_slice(&altered);
        a.readback[field..field + 4].copy_from_slice(&altered);
        rejects(&a);
        a.runtime[addend..addend + 8].copy_from_slice(&original_addend.to_le_bytes());
        a.bytes[field..field + 4].copy_from_slice(&original_field.to_le_bytes());
        a.readback[field..field + 4].copy_from_slice(&original_field.to_le_bytes());

        // The entire original actual report is retained. Equal corrupted
        // report/seal pairs must still fail independent source/decoded
        // replay, not merely the equality check.
        a.report.normal ^= 1;
        rejects(&a);
        a.report_seal.normal ^= 1;
        rejects(&a);
        a.report.normal ^= 1;
        a.report_seal.normal ^= 1;
        let full = a
            .report
            .histories
            .iter()
            .position(|h| {
                h.schedule.len() == a.report.reserve_bound
                    && matches!(&h.outcome, HeapMapModelRun::Complete(_))
            })
            .unwrap();
        let short = a
            .report
            .histories
            .iter()
            .position(|h| {
                h.schedule.len() < a.report.reserve_bound
                    && matches!(&h.outcome, HeapMapModelRun::Complete(_))
            })
            .unwrap();
        let missing = a
            .report
            .histories
            .iter()
            .position(|h| matches!(&h.outcome, HeapMapModelRun::MissingResponse(_)))
            .unwrap();
        for index in [full, short] {
            for r in [&mut a.report, &mut a.report_seal] {
                let HeapMapModelRun::Complete(o) = &mut r.histories[index].outcome else {
                    panic!()
                };
                o.elf.exit_arg ^= 256;
            }
            rejects(&a);
            for r in [&mut a.report, &mut a.report_seal] {
                let HeapMapModelRun::Complete(o) = &mut r.histories[index].outcome else {
                    panic!()
                };
                o.elf.exit_arg ^= 256;
            }
        }
        for r in [&mut a.report, &mut a.report_seal] {
            let HeapMapModelRun::MissingResponse(o) = &mut r.histories[missing].outcome else {
                panic!()
            };
            o.requested_bytes += 24;
        }
        rejects(&a);
        for r in [&mut a.report, &mut a.report_seal] {
            let HeapMapModelRun::MissingResponse(o) = &mut r.histories[missing].outcome else {
                panic!()
            };
            o.requested_bytes -= 24;
        }

        // Other compiler-owned modes are not accepted as support
        // provenance (compile objects only, never link/execute a child).
        let set = crate::buffer_link::compile_heap_set_runtime().unwrap();
        let large = crate::buffer_link::compile_heap_map_runtime_tier(
            crate::buffer_link::HeapMapRuntimeTier::Slots16,
        )
        .unwrap();
        for wrong in [set, large] {
            let saved = std::mem::replace(&mut a.runtime, wrong.into_boxed_slice());
            rejects(&a);
            a.runtime = saved;
        }
        a.check_binding(&p, route).unwrap();
    }
}
