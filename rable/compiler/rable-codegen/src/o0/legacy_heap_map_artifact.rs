//! Original proof-bound immutable LegacyMap model data. One original
//! classification of the borrowed sealed proof's exact source is required
//! at construction. The same candidate, trusted runtime and readback remain
//! retained; replay independently constructs and checks one original
//! source/reference/actual row at a time against the single retained report.
//! No second stored actual corpus, relink, path, fallback or native authority.
use super::super::{
    experimental::OwnO0Error, experimental_heap::OwnO0HeapObjectRoute,
    legacy_heap_map_runtime_binding::bind_legacy_map_runtime, wide_map_abi::Proof,
    wide_map_reloc::WideMapObject, wide_map_validate::Retained,
};
use super::{
    OwnO0LegacyHeapMapHistory, OwnO0LegacyHeapMapModelReport, R, RuntimeCorrespondence, err,
};
use crate::heap_map_compare::{
    FUEL, check_altered_machine_history, classify_source, compare_catalog, compare_machine_history,
    compare_observed_extent, decoded_tier, observe, prepare_replay_history, schedules,
    sparse4096_machine_extent,
};
use rable_logic::heap_map_proof::VerifiedHeapMap;
use rable_mir::heap_map_graph::HeapMapTier;
use rable_semantics::{
    HeapMapModelRun, model_closed_heap_map_elf_tier_checked,
    resource_reference::ReserveResponse::Available,
};
use std::collections::BTreeSet;

// Only compact report facts are duplicated. The actual operation/event/
// mapping histories are retained ONCE and compared to fresh streamed rows.
#[derive(Clone, Debug, Eq, PartialEq)]
struct Summary<'p> {
    source: &'p str,
    tier: HeapMapTier,
    reserve_bound: usize,
    rows: usize,
    full: usize,
    short_complete: usize,
    short_incomplete: usize,
    normal: u8,
    statuses: BTreeSet<u8>,
    sparse_peak: Option<u64>,
    sparse_max_events: Option<usize>,
    runtime: RuntimeCorrespondence,
}
impl<'p> Summary<'p> {
    fn from_report(r: &OwnO0LegacyHeapMapModelReport<'p>) -> Self {
        Self {
            source: r.source,
            tier: r.tier,
            reserve_bound: r.reserve_bound,
            rows: r.histories.len(),
            full: r.full,
            short_complete: r.short_complete,
            short_incomplete: r.short_incomplete,
            normal: r.normal,
            statuses: r.statuses.clone(),
            sparse_peak: r.sparse_peak,
            sparse_max_events: r.sparse_max_events,
            runtime: r.runtime,
        }
    }

    fn into_report(
        self,
        histories: Vec<OwnO0LegacyHeapMapHistory>,
    ) -> R<OwnO0LegacyHeapMapModelReport<'p>> {
        if histories.len() != self.rows {
            return Err(err(
                "retained actual history count differs from independent summary",
            ));
        }
        Ok(OwnO0LegacyHeapMapModelReport {
            source: self.source,
            tier: self.tier,
            reserve_bound: self.reserve_bound,
            histories,
            full: self.full,
            short_complete: self.short_complete,
            short_incomplete: self.short_incomplete,
            normal: self.normal,
            statuses: self.statuses,
            sparse_peak: self.sparse_peak,
            sparse_max_events: self.sparse_max_events,
            runtime: self.runtime,
        })
    }
}

// One classifier invocation at construction only. An explicit with-tier
// proof whose graph/histories or source-selected tier differ cannot enter
// this artifact route. TypedMap is a separate proof/route, never retried.
fn require_original_classification(proof: &VerifiedHeapMap) -> R<()> {
    let source = proof.graph().source();
    let classified = classify_source(source)?;
    let selected = classified
        .into_legacy()
        .ok_or_else(|| err("original classifier did not select LegacyMap"))?;
    if selected.graph() != proof.graph() || selected.histories() != proof.histories() {
        return Err(err(
            "supplied sealed proof is not the exact original classified legacy proof",
        ));
    }
    Ok(())
}

// The source-derived reference row is reconstructed in every iteration.
// Both construction and replay use precisely this streaming observer, never
// a copied report/expected model trajectory. The callback either retains
// the original observation once or compares it immediately and drops it.
fn stream_rows<'p>(
    proof: &'p VerifiedHeapMap,
    candidate: &WideMapObject<'_>,
    image: &[u8],
    runtime: RuntimeCorrespondence,
    mut check: impl FnMut() -> R<()>,
    mut visit: impl FnMut(usize, OwnO0LegacyHeapMapHistory) -> R<()>,
) -> R<Summary<'p>> {
    let graph = proof.graph();
    let k = graph.positive_reserve_sites();
    if !matches!(candidate.proof(), Proof::Legacy(p) if std::ptr::eq(p, proof))
        || k > graph.tier().max_positive_reserve_sites()
        || graph.sites().len() > graph.tier().max_operations()
    {
        return Err(err("original candidate identity or source extent differs"));
    }
    let full_count = 1usize << k;
    let row_count = 2 * full_count - 1;
    if proof.histories().len() != row_count {
        return Err(err("original source history coverage differs"));
    }
    check()?;
    let plan = candidate.bind_linked_image(image)?;
    compare_catalog(graph, plan)?;
    let mut wrong_catalog = plan.clone();
    if wrong_catalog.sites.len() < 2 {
        return Err(err("original map create/drop catalog absent"));
    }
    wrong_catalog.sites.swap(0, 1);
    if compare_catalog(graph, &wrong_catalog).is_ok() {
        return Err(err("altered original catalog accepted"));
    }
    for other in [
        HeapMapTier::Slots8,
        HeapMapTier::Slots16,
        HeapMapTier::Slots64,
        HeapMapTier::Slots256,
        HeapMapTier::Slots4096,
    ] {
        if other == graph.tier() {
            continue;
        }
        let wrong_tier = decoded_tier(other);
        let expected = if plan.sites.len() > wrong_tier.max_sites() {
            "heap map decoded work bound exceeded"
        } else {
            "tier marker"
        };
        if !matches!(
            model_closed_heap_map_elf_tier_checked(image, FUEL, plan, &[], wrong_tier),
            Err(e) if e.contains(expected)
        ) {
            return Err(err("cross-tier marker/work bound not rejected exactly"));
        }
    }

    let mut rows = 0;
    let mut full = 0;
    let mut short_complete = 0;
    let mut short_incomplete = 0;
    let mut normal = None;
    let mut statuses = BTreeSet::new();
    let mut sparse_peak = (graph.tier() == HeapMapTier::Slots4096).then_some(0u64);
    let mut sparse_max_events = sparse_peak.map(|_| 0usize);
    for (_, responses) in schedules(k) {
        let history = prepare_replay_history(proof, responses)?;
        check()?;
        let actual = observe(graph, image, plan, &history.responses)?;
        compare_machine_history(graph, plan, &history, &actual)?;
        compare_observed_extent(graph, &actual)?;
        let operations = match &actual {
            HeapMapModelRun::Complete(o) => {
                if o.elf.instructions > FUEL {
                    return Err(err("original machine fuel bound exceeded"));
                }
                statuses.insert(o.elf.exit);
                if history.responses.len() == k {
                    full += 1;
                    if history.responses.iter().all(|&r| r == Available)
                        && normal.replace(o.elf.exit).is_some()
                    {
                        return Err(err("duplicate original normal schedule"));
                    }
                } else {
                    short_complete += 1;
                }
                &o.operations
            }
            HeapMapModelRun::MissingResponse(o) => {
                if history.responses.len() == k {
                    return Err(err("original full schedule missing response"));
                }
                short_incomplete += 1;
                &o.operations
            }
        };
        if let (Some(peak), Some(max_events)) = (&mut sparse_peak, &mut sparse_max_events) {
            let (row_peak, row_events) = sparse4096_machine_extent(operations)?;
            *peak = (*peak).max(row_peak);
            *max_events = (*max_events).max(row_events);
        }
        // The existing original mutator consumes one row. The accepted
        // actual row is retained independently, and only this transient
        // clone is ever made, even for the sparse 4096-slot profile.
        check_altered_machine_history(graph, plan, &history, actual.clone())?;
        check()?;
        visit(
            rows,
            OwnO0LegacyHeapMapHistory {
                schedule: history.responses,
                outcome: actual,
            },
        )?;
        rows += 1;
    }
    if rows != row_count
        || full != full_count
        || short_complete + short_incomplete != full_count - 1
        || observe(graph, image, plan, &vec![Available; k + 1]).is_ok()
    {
        return Err(err(
            "original full/prefix coverage or schedule bound differs",
        ));
    }
    check()?;
    candidate.bind_linked_image(image)?;
    Ok(Summary {
        source: graph.source(),
        tier: graph.tier(),
        reserve_bound: k,
        rows,
        full,
        short_complete,
        short_incomplete,
        normal: normal.ok_or_else(|| err("original normal schedule absent"))?,
        statuses,
        sparse_peak,
        sparse_max_events,
        runtime,
    })
}

/// Read-only original LegacyMap model bytes and report. This is a finite
/// model-data token, not an accepted executable, publisher or NativeReady
/// token. The original source-bound caller, runtime and full independent
/// retained image readback stay private. No general filesystem or execution
/// authority is associated with these bytes.
pub struct OwnO0LegacyHeapMapLinkedArtifact<'p> {
    candidate: WideMapObject<'p>,
    runtime: Box<[u8]>,
    bytes: Box<[u8]>,
    readback: Box<[u8]>,
    report: OwnO0LegacyHeapMapModelReport<'p>,
    report_seal: Summary<'p>,
}
impl std::fmt::Debug for OwnO0LegacyHeapMapLinkedArtifact<'_> {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        out.debug_struct("OwnO0LegacyHeapMapLinkedArtifact")
            .field("byte_len", &self.bytes.len())
            .field("tier", &self.report.tier)
            .field("runtime", &self.report.runtime)
            .field("history_counts", &self.report.history_counts())
            .finish_non_exhaustive()
    }
}
impl<'p> OwnO0LegacyHeapMapLinkedArtifact<'p> {
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }
    pub fn report(&self) -> &OwnO0LegacyHeapMapModelReport<'p> {
        &self.report
    }
    pub fn route(&self) -> OwnO0HeapObjectRoute {
        OwnO0HeapObjectRoute::LegacyMap
    }

    /// Recheck the retained source-bound caller and exact five-tier runtime
    /// correspondence before and after independent streaming replay of the
    /// actual full, short-completed and precisely missing-response histories.
    /// No relink, fresh classification, private file or generated host run.
    pub fn check_binding(
        &self,
        proof: &VerifiedHeapMap,
        route: OwnO0HeapObjectRoute,
    ) -> Result<(), OwnO0Error> {
        let check = || -> R<()> {
            if route != self.route()
                || !matches!(self.candidate.proof(), Proof::Legacy(p) if std::ptr::eq(p, proof))
                || self.report.source != proof.graph().source()
                || self.bytes != self.readback
                || Summary::from_report(&self.report) != self.report_seal
            {
                return Err(err(
                    "retained original proof/route/readback/report facts differ",
                ));
            }
            self.candidate.check(Proof::Legacy(proof))?;
            let runtime = bind_legacy_map_runtime(&self.candidate, &self.runtime, &self.bytes)?;
            if runtime != self.report.runtime {
                return Err(err(
                    "retained measured legacy runtime correspondence differs",
                ));
            }
            let replay = stream_rows(
                proof,
                &self.candidate,
                &self.bytes,
                runtime,
                || Ok(()),
                |i, actual| {
                    let retained = self
                        .report
                        .histories
                        .get(i)
                        .ok_or_else(|| err("retained actual row absent"))?;
                    if retained.schedule != actual.schedule || retained.outcome != actual.outcome {
                        return Err(err(
                            "retained exact original decoded history differs from replay",
                        ));
                    }
                    // actual is dropped here. No second stored replay corpus.
                    Ok(())
                },
            )?;
            if replay != self.report_seal
                || bind_legacy_map_runtime(&self.candidate, &self.runtime, &self.bytes)? != runtime
                || Summary::from_report(&self.report) != replay
            {
                return Err(err("retained exact replay summary or runtime differs"));
            }
            self.candidate.bind_linked_image(&self.bytes)?;
            Ok(())
        };
        check().map_err(OwnO0Error::BindingRejected)
    }
}

/// Explicit original LegacyMap model-data construction. Validate the
/// supplied proof against one original source classification; no with-tier
/// retry, alternate dialect or caller-controlled runtime/path. The genuine
/// candidate remains borrowed from that sealed proof for the artifact's
/// lifetime. The single private 0400 inode is reread and destroyed before
/// the immutable data is returned.
pub fn compile_experimental_own_legacy_heap_map_linked<'p>(
    proof: &'p VerifiedHeapMap,
    route: OwnO0HeapObjectRoute,
) -> Result<OwnO0LegacyHeapMapLinkedArtifact<'p>, OwnO0Error> {
    if route != OwnO0HeapObjectRoute::LegacyMap {
        return Err(OwnO0Error::RouteRejected(err(
            "explicit original LegacyMap route required",
        )));
    }
    require_original_classification(proof).map_err(OwnO0Error::RouteRejected)?;
    compile_original_legacy(proof)
}

// Only the public borrowed-proof entry above (which reclassifies exactly once)
// or the original selected-profile seam below may reach this constructor.
struct CheckedLegacy<'p> {
    candidate: WideMapObject<'p>,
    runtime: Vec<u8>,
    held: Retained,
    report: OwnO0LegacyHeapMapModelReport<'p>,
    seal: Summary<'p>,
}

fn check_original_legacy<'p>(
    proof: &'p VerifiedHeapMap,
    parent: Option<&std::path::Path>,
) -> Result<CheckedLegacy<'p>, OwnO0Error> {
    let candidate =
        WideMapObject::build(Proof::Legacy(proof)).map_err(OwnO0Error::RouteRejected)?;
    let runtime = crate::buffer_link::compile_heap_map_runtime_tier(candidate.runtime().tier)
        .map_err(OwnO0Error::BindingRejected)?;
    let held = match parent {
        Some(parent) => Retained::link_in(&candidate, &runtime, Some(parent)),
        None => Retained::link(&candidate, &runtime),
    }
    .map_err(OwnO0Error::BindingRejected)?;
    held.check().map_err(OwnO0Error::BindingRejected)?;
    let correspondence = bind_legacy_map_runtime(&candidate, &runtime, &held.bytes)
        .map_err(OwnO0Error::BindingRejected)?;
    let mut histories = Vec::new();
    let seal = stream_rows(
        proof,
        &candidate,
        &held.bytes,
        correspondence,
        || held.check(),
        |i, row| {
            if i != histories.len() {
                return Err(err("original actual row order differs"));
            }
            histories.push(row);
            Ok(())
        },
    )
    .map_err(OwnO0Error::ModelRejected)?;
    held.check().map_err(OwnO0Error::BindingRejected)?;
    if bind_legacy_map_runtime(&candidate, &runtime, &held.bytes)
        .map_err(OwnO0Error::BindingRejected)?
        != correspondence
    {
        return Err(OwnO0Error::BindingRejected(err(
            "retained legacy runtime changed",
        )));
    }
    let report = seal
        .clone()
        .into_report(histories)
        .map_err(OwnO0Error::BindingRejected)?;
    Ok(CheckedLegacy {
        candidate,
        runtime,
        held,
        report,
        seal,
    })
}

fn compile_original_legacy(
    proof: &VerifiedHeapMap,
) -> Result<OwnO0LegacyHeapMapLinkedArtifact<'_>, OwnO0Error> {
    let route = OwnO0HeapObjectRoute::LegacyMap;
    let CheckedLegacy {
        candidate,
        runtime,
        held,
        report,
        seal,
    } = check_original_legacy(proof, None)?;
    let (bytes, readback) = held.finish_image().map_err(OwnO0Error::BindingRejected)?;
    let artifact = OwnO0LegacyHeapMapLinkedArtifact {
        candidate,
        runtime: runtime.into_boxed_slice(),
        bytes: bytes.into_boxed_slice(),
        readback: readback.into_boxed_slice(),
        report,
        report_seal: seal,
    };
    artifact.check_binding(proof, route)?;
    Ok(artifact)
}

/// Original classified profile publication; retain actual histories only
/// once, comparing transient replay rows as in the immutable artifact API.
#[cfg(feature = "own-o0-heap-map-profile")]
pub(in crate::o0) fn publish_selected_legacy_profile<T>(
    source: &str,
    classified: rable_logic::heap_map_proof::ClassifiedMapProof,
    output: &std::path::Path,
    summary: impl FnOnce(&OwnO0LegacyHeapMapModelReport<'_>) -> Result<T, String>,
) -> Result<T, String> {
    let inputs = crate::heap_map_compare::prepare_classified_legacy(source, classified)?;
    let proof = inputs.verified;
    drop(inputs.histories);
    let parent = output.parent().ok_or("legacy map output parent absent")?;
    let CheckedLegacy {
        candidate,
        runtime,
        held,
        report,
        seal,
    } = check_original_legacy(&proof, Some(parent)).map_err(|why| why.to_string())?;
    let result = summary(&report)?;
    candidate.check(Proof::Legacy(&proof))?;
    let correspondence = bind_legacy_map_runtime(&candidate, &runtime, &held.bytes)?;
    let replay = stream_rows(
        &proof,
        &candidate,
        &held.bytes,
        correspondence,
        || held.check(),
        |i, actual| {
            let expected = report
                .histories
                .get(i)
                .ok_or_else(|| err("original profile row absent"))?;
            if expected.schedule != actual.schedule || expected.outcome != actual.outcome {
                return Err(err("original legacy Map profile history differs"));
            }
            Ok(())
        },
    )?;
    if replay != seal
        || Summary::from_report(&report) != seal
        || bind_legacy_map_runtime(&candidate, &runtime, &held.bytes)? != correspondence
    {
        return Err(err("original legacy Map held replay differs"));
    }
    held.publish_profile(output)?;
    Ok(result)
}

// Consume the original sealed classification before any emitter is consulted.
// Preserve the old source/reference preparation order, then release that
// corpus before constructing the single streamed actual report. The callback
// receives the original borrowed proof and artifact together; neither can
// escape this scope or trigger a second classification.
#[cfg(all(test, feature = "own-o0-heap-map-profile"))]
fn with_selected_legacy_artifact<T>(
    source: &str,
    classified: rable_logic::heap_map_proof::ClassifiedMapProof,
    finish: impl FnOnce(&VerifiedHeapMap, &OwnO0LegacyHeapMapLinkedArtifact<'_>) -> Result<T, String>,
) -> Result<T, String> {
    let inputs = crate::heap_map_compare::prepare_classified_legacy(source, classified)?;
    let proof = inputs.verified;
    drop(inputs.histories);
    let artifact = compile_original_legacy(&proof).map_err(|why| why.to_string())?;
    finish(&proof, &artifact)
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
        let (rows, rem) = sec.data().unwrap().as_chunks::<24>();
        assert!(rem.is_empty());
        let index = rows
            .iter()
            .position(|row| u64::from_le_bytes(row[..8].try_into().unwrap()) == field)
            .unwrap();
        base + index * 24
    }

    #[cfg(feature = "own-o0-heap-map-profile")]
    #[test]
    fn exact_classified_legacy_profile_refuses_wrong_source_and_typed_before_link_no_launch() {
        let source = include_str!("../../tests/fixtures/public_heap_map_collision.rb");
        let typed = include_str!("../../tests/fixtures/public_typed_heap_map_status.rb");
        for (requested, classified_source, expected) in [
            (source, typed, "map proof missing legacy graph"),
            (typed, source, "heap map source proof coverage mismatch"),
        ] {
            let classified = classify_source(classified_source).unwrap();
            let err = with_selected_legacy_artifact::<()>(requested, classified, |_, _| {
                panic!("rejected classified proof reached model artifact")
            })
            .unwrap_err();
            assert_eq!(err, expected);
        }
        let classified = classify_source(source).unwrap();
        let checked = with_selected_legacy_artifact(source, classified, |proof, artifact| {
            assert_eq!(proof.graph().source(), source);
            assert_eq!(artifact.report().history_counts(), (2, 0, 1));
            assert_eq!(artifact.report().normal_status(), 37);
            artifact
                .check_binding(proof, OwnO0HeapObjectRoute::LegacyMap)
                .map_err(|why| why.to_string())?;
            Ok(())
        });
        checked.unwrap();
    }

    #[test]
    fn exact_legacy_map_artifact_paired_image_runtime_and_report_mutations_no_launch() {
        let source = include_str!("../../tests/fixtures/public_heap_map_16.rb");
        let proof = rable_logic::heap_map_proof::verify_minimum_tier(source).unwrap();
        let route = OwnO0HeapObjectRoute::LegacyMap;
        let mut a = compile_experimental_own_legacy_heap_map_linked(&proof, route).unwrap();
        let reject = |a: &OwnO0LegacyHeapMapLinkedArtifact<'_>| {
            assert!(matches!(
                a.check_binding(&proof, route),
                Err(OwnO0Error::BindingRejected(_))
            ));
        };
        assert_eq!(a.report.normal_status(), 61);
        a.check_binding(&proof, route).unwrap();
        a.bytes[0] ^= 1;
        reject(&a);
        a.bytes[0] ^= 1;
        let (
            caller,
            start,
            code,
            state,
            marker,
            original_code,
            original_state,
            original_marker,
            addend,
        ) = {
            let linked = Elf::parse(a.bytes.as_ref()).unwrap();
            let original = Elf::parse(a.runtime.as_ref()).unwrap();
            (
                offset(&linked, "rable_main"),
                offset(&linked, "_start"),
                offset(&linked, "rable_map_create"),
                offset(&linked, "rable_map_state"),
                offset(&linked, "rable_map_tier"),
                offset(&original, "rable_map_create"),
                offset(&original, "rable_map_state"),
                offset(&original, "rable_map_tier"),
                rela_at(&original, ".rela.text.rable_map_create", 0x1a) + 16,
            )
        };
        let call = caller + a.candidate.emission().relocations()[0].opcode_offset + 1;
        for at in [caller, call, start + 8, code + 3, state + 512, marker] {
            a.bytes[at] ^= 1;
            a.readback[at] ^= 1;
            reject(&a);
            a.bytes[at] ^= 1;
            a.readback[at] ^= 1;
        }
        for (original, linked) in [
            (original_code, code),
            (original_state + 512, state + 512),
            (original_marker, marker),
        ] {
            a.runtime[original] ^= 1;
            a.bytes[linked] ^= 1;
            a.readback[linked] ^= 1;
            reject(&a);
            a.runtime[original] ^= 1;
            a.bytes[linked] ^= 1;
            a.readback[linked] ^= 1;
        }
        let old_addend = i64::from_le_bytes(a.runtime[addend..addend + 8].try_into().unwrap());
        let field = code + 0x1a;
        let old_field = u32::from_le_bytes(a.bytes[field..field + 4].try_into().unwrap());
        a.runtime[addend..addend + 8].copy_from_slice(&(old_addend + 32).to_le_bytes());
        let changed = old_field.wrapping_add(32).to_le_bytes();
        a.bytes[field..field + 4].copy_from_slice(&changed);
        a.readback[field..field + 4].copy_from_slice(&changed);
        reject(&a);
        a.runtime[addend..addend + 8].copy_from_slice(&old_addend.to_le_bytes());
        a.bytes[field..field + 4].copy_from_slice(&old_field.to_le_bytes());
        a.readback[field..field + 4].copy_from_slice(&old_field.to_le_bytes());

        // Corrupt report only, then both report and compact seal. No cached
        // actual replay can make these equal pairs acceptable.
        a.report.normal ^= 1;
        reject(&a);
        a.report_seal.normal ^= 1;
        reject(&a);
        a.report.normal ^= 1;
        a.report_seal.normal ^= 1;
        a.report.runtime.relative -= 1;
        a.report_seal.runtime.relative -= 1;
        reject(&a);
        a.report.runtime.relative += 1;
        a.report_seal.runtime.relative += 1;

        let full = a
            .report
            .histories
            .iter()
            .position(|row| matches!(&row.outcome, HeapMapModelRun::Complete(_)))
            .unwrap();
        let HeapMapModelRun::Complete(o) = &mut a.report.histories[full].outcome else {
            unreachable!()
        };
        o.elf.exit_arg ^= 256;
        reject(&a);
        let HeapMapModelRun::Complete(o) = &mut a.report.histories[full].outcome else {
            unreachable!()
        };
        o.elf.exit_arg ^= 256;
        let owner = o.operations[0].result[0];
        o.operations[0].result[0] = 0;
        reject(&a);
        let HeapMapModelRun::Complete(o) = &mut a.report.histories[full].outcome else {
            unreachable!()
        };
        o.operations[0].result[0] = owner;

        let missing = a
            .report
            .histories
            .iter()
            .position(|row| matches!(&row.outcome, HeapMapModelRun::MissingResponse(_)))
            .unwrap();
        let HeapMapModelRun::MissingResponse(o) = &mut a.report.histories[missing].outcome else {
            unreachable!()
        };
        o.requested_bytes ^= 1;
        reject(&a);
        let HeapMapModelRun::MissingResponse(o) = &mut a.report.histories[missing].outcome else {
            unreachable!()
        };
        o.requested_bytes ^= 1;
        o.args[0] ^= 1;
        reject(&a);
        let HeapMapModelRun::MissingResponse(o) = &mut a.report.histories[missing].outcome else {
            unreachable!()
        };
        o.args[0] ^= 1;
        a.report.histories.swap(0, 1);
        reject(&a);
        a.report.histories.swap(0, 1);
        a.check_binding(&proof, route).unwrap();
    }
}
