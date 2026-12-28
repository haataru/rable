//! Bounded typed heap-map machine admission. No generated process during
//! build, no legacy graph conversion. One retained image for every history.
use crate::heap_map_gate::HeapMapArtifactReport;
#[cfg(test)]
use crate::typed_sequence_kernel::heap_map_fixture::link_typed_heap_map;
use crate::typed_sequence_kernel::heap_map_fixture::{
    LinkedTypedHeapMap, link_typed_heap_map_selected_in,
};
#[cfg(test)]
use rable_logic::heap_map_proof::verify_typed;
use rable_logic::heap_map_proof::{
    ClassifiedMapProof, TypedCompletion, TypedHistory, VerifiedTypedHeapMap,
};
use rable_mir::heap_map_graph::{self as graph, Operation, TypedGraph};
#[cfg(test)]
use rable_mir::typed_map_scalar::{CollectionType, ScalarKind};
use rable_semantics::{
    HeapMapModelRun, HeapMapOperation as M, HeapMapPlan, HeapMapTier,
    ResourceFixtureAllocation as A, model_closed_heap_map_elf_tier_checked,
    resource_reference::ReserveResponse::{self, Available, Denied},
    typed_heap_map_bridge::{TypedEvaluation, compare_typed_machine},
    typed_heap_map_observation::check_canonical_observation,
};

#[cfg(test)]
const STATUS: &str = include_str!("heap_map_gate_fixtures/typed_i16_bool_peer.rb");
#[cfg(test)]
const PAYLOAD: &str = include_str!("heap_map_gate_fixtures/typed_u8_i16_peer.rb");
const FUEL: u64 = 1_000_000;

fn slot(n: usize) -> Result<u16, String> {
    u16::try_from(n).map_err(|_| "typed map frame slot extent".into())
}

/// Reconstruct independently from the sealed source, not the emitter's
/// describe/slot helpers or a caller-provided type/role catalog.
fn compare_plan(graph: &TypedGraph, plan: &HeapMapPlan) -> Result<(), String> {
    let count = graph.owner_types().len();
    let marker = count
        .checked_add(
            graph
                .result_types()
                .len()
                .checked_mul(2)
                .ok_or("typed result extent")?,
        )
        .ok_or("typed marker extent")?;
    if plan.owner_slots != (0..count).map(slot).collect::<Result<Vec<_>, _>>()?
        || plan.sites.len() != graph.sites().len()
        || plan.marker_slot != slot(marker)?
        || plan.slot_words != slot(marker + 1)?
        || plan.frame_size > 4096
        || !plan.frame_size.is_multiple_of(16)
        || !plan.slot_offset.is_multiple_of(8)
        || plan
            .slot_offset
            .checked_add(u32::from(plan.slot_words) * 8)
            .is_none_or(|end| end > plan.frame_size)
    {
        return Err("typed map source/plan geometry mismatch".into());
    }
    for (index, (src, actual)) in graph.sites().iter().zip(&plan.sites).enumerate() {
        let (kind, owner, moved, result) = match src.operation {
            Operation::Empty { owner } => (M::Create, owner, None, None),
            Operation::Reserve { owner, dest, .. } => {
                (M::Reserve, owner, None, Some((dest, false)))
            }
            Operation::Put { owner, dest, .. } => (M::Put, owner, None, Some((dest, true))),
            Operation::Get { owner, dest, .. } => (M::Get, owner, None, Some((dest, true))),
            Operation::Remove { owner, dest, .. } => (M::Remove, owner, None, Some((dest, true))),
            Operation::Move { source, dest } => (M::Move, source, Some(slot(dest)?), None),
            Operation::Drop { owner } => (M::Drop, owner, None, None),
        };
        let (status, value) = match result {
            Some((dest, pair)) => {
                let idx = count
                    .checked_add(dest.checked_mul(2).ok_or("typed result extent")?)
                    .ok_or("typed result extent")?;
                (
                    Some(slot(idx)?),
                    if pair { Some(slot(idx + 1)?) } else { None },
                )
            }
            None => (None, None),
        };
        if actual.operation != kind
            || actual.owner != slot(owner)?
            || actual.dest != moved
            || actual.status != status
            || actual.value != value
            || actual.marker.value != slot(index + 1)?
            || actual.offset >= actual.marker.start
            || actual.marker.start >= actual.marker.end
            || index
                .checked_sub(1)
                .is_some_and(|p| plan.sites[p].marker.end > actual.offset)
        {
            return Err(format!("typed map source/plan site {index} mismatch"));
        }
    }
    Ok(())
}

fn compare_decoded(
    graph: &TypedGraph,
    plan: &HeapMapPlan,
    h: &TypedHistory,
    reference: &TypedEvaluation,
    actual: &HeapMapModelRun,
) -> Result<(), String> {
    compare_plan(graph, plan)?;
    check_canonical_observation(graph.owner_types(), graph.return_kind(), plan, actual)
        .map_err(|e| format!("typed canonical observer: {e:?}"))?;
    compare_typed_machine(reference, actual).map_err(|e| format!("typed raw footprint: {e:?}"))?;
    match (h.completion, actual) {
        (TypedCompletion::Returned(ret), HeapMapModelRun::Complete(actual)) => {
            let returned = graph
                .return_kind()
                .encode(ret)
                .map_err(|e| format!("typed return: {e:?}"))?;
            if actual.tier != HeapMapTier::Slots8
                || returned > 255
                || actual.elf.exit_arg != returned
                || u64::from(actual.elf.exit) != returned
                || actual.elf.instructions == 0
                || actual.operations.len() != h.steps.len()
                || actual.allocations_consumed != h.consumed
                || actual.unused_allocations != h.unused
                || actual.operations.last().is_none_or(|s| {
                    !s.owners_after.is_empty() || !s.table_after.is_empty() || !s.after.is_empty()
                })
            {
                return Err("typed decoded complete history/return/cleanup mismatch".into());
            }
        }
        (
            TypedCompletion::MissingResponse {
                site,
                owner,
                target,
            },
            HeapMapModelRun::MissingResponse(actual),
        ) => {
            let descriptor = plan
                .sites
                .get(site)
                .ok_or("typed missing reserve descriptor")?;
            let prior = actual
                .operations
                .last()
                .ok_or("typed missing reserve prior owner")?;
            let owner = slot(owner)?;
            let token = prior
                .owners_after
                .iter()
                .find_map(|&(r, t)| (r == owner).then_some(t))
                .ok_or("typed missing owner token")?;
            if actual.tier != HeapMapTier::Slots8
                || actual.site as usize != site
                || actual.offset != descriptor.offset
                || descriptor.owner != owner
                || actual.operations.len() != h.steps.len()
                || actual.operations.len() != site
                || actual.allocations_consumed != h.consumed
                || h.consumed != h.responses.len()
                || h.unused != 0
                || actual.requested_bytes
                    != target
                        .checked_mul(graph::SLOT_BYTES)
                        .ok_or("typed extent overflow")?
                || actual.args != [token, target, 0, 0]
                || actual.owners != prior.owners_after
                || actual.tables != prior.table_after
                || actual.mappings != prior.after
            {
                return Err("typed decoded missing response mismatch".into());
            }
        }
        _ => return Err("typed decoded unexpected completion".into()),
    }
    Ok(())
}

fn check_link_binding(
    proof: &VerifiedTypedHeapMap,
    image: &LinkedTypedHeapMap,
) -> Result<(), String> {
    if proof.graph() != image.graph() {
        return Err("typed proof/retained image source or shape differs".into());
    }
    image.check()?;
    compare_plan(proof.graph(), image.plan())
}

fn observe(
    image: &LinkedTypedHeapMap,
    responses: &[ReserveResponse],
) -> Result<HeapMapModelRun, String> {
    if responses.len() > image.graph().positive_reserve_sites() {
        return Err("typed response catalog extent mismatch".into());
    }
    let schedule: Vec<_> = responses
        .iter()
        .map(|r| match r {
            Available => A::Available,
            Denied => A::Denied,
        })
        .collect();
    model_closed_heap_map_elf_tier_checked(
        image.bytes(),
        FUEL,
        image.plan(),
        &schedule,
        HeapMapTier::Slots8,
    )
}

fn match_all(
    proof: &VerifiedTypedHeapMap,
    image: &LinkedTypedHeapMap,
) -> Result<Vec<HeapMapModelRun>, String> {
    check_link_binding(proof, image)?;
    if proof.histories().len() != proof.references().len() {
        return Err("typed proof/reference extent".into());
    }
    let mut runs = Vec::new();
    for (h, reference) in proof.histories().iter().zip(proof.references()) {
        image.check()?;
        let actual = observe(image, &h.responses)?;
        compare_decoded(proof.graph(), image.plan(), h, reference, &actual)?;
        image.check()?;
        runs.push(actual);
    }
    Ok(runs)
}

/// Selected source proof is sealed by `verify_classified`. An explicit private
/// proof cannot be wrapped into this token, even with identical graph/bytes.
pub(crate) struct SelectedTypedMapInputs {
    selected: ClassifiedMapProof,
}
impl SelectedTypedMapInputs {
    pub(crate) fn proof(&self) -> &VerifiedTypedHeapMap {
        self.selected.typed().expect("sealed selected typed proof")
    }
    fn new(selected: ClassifiedMapProof, source: &str) -> Result<Self, String> {
        let proof = selected.typed().ok_or("map proof is not selected typed")?;
        let graph = proof.graph();
        let k = graph.positive_reserve_sites();
        if graph.source() != source
            || graph.tier() != graph::HeapMapTier::Slots8
            || k > graph::MAX_POSITIVE_RESERVE_SITES
            || proof.histories().len() != (1usize << (k + 1)) - 1
            || proof.references().len() != proof.histories().len()
        {
            return Err("selected typed map source/tier/proof coverage differs".into());
        }
        Ok(Self { selected })
    }
}

/// Private-to-gate constructor; the emitter only has the artifact accessor.
/// Exact identity, checked typed graph, raw/typed independent observations,
/// and all finite response histories are required before publication.
pub(crate) struct TypedModelMatched<'a> {
    artifact: &'a LinkedTypedHeapMap,
    report: HeapMapArtifactReport,
}
impl<'a> TypedModelMatched<'a> {
    pub(crate) fn artifact(&self) -> &'a LinkedTypedHeapMap {
        self.artifact
    }
    fn check(
        selected: &SelectedTypedMapInputs,
        artifact: &'a LinkedTypedHeapMap,
    ) -> Result<Self, String> {
        if !artifact.is_typed_public_candidate() {
            return Err("private typed image cannot publish".into());
        }
        let proof = selected.proof();
        check_link_binding(proof, artifact)?;
        let retained = artifact.bytes().to_vec();
        let k = proof.graph().positive_reserve_sites();
        let runs = match_all(proof, artifact)?;
        let schedules = (0..=k).flat_map(|len| {
            (0..(1usize << len)).map(move |mask| {
                (0..len)
                    .map(|bit| {
                        if mask & (1 << bit) == 0 {
                            Available
                        } else {
                            Denied
                        }
                    })
                    .collect::<Vec<_>>()
            })
        });
        if runs.len() != (1usize << (k + 1)) - 1 {
            return Err("typed exact model schedule extent differs".into());
        }
        for other in [
            HeapMapTier::Slots16,
            HeapMapTier::Slots64,
            HeapMapTier::Slots256,
            HeapMapTier::Slots4096,
        ] {
            let wrong = model_closed_heap_map_elf_tier_checked(
                artifact.bytes(),
                FUEL,
                artifact.plan(),
                &[],
                other,
            );
            if !matches!(wrong, Err(e) if e.contains("tier marker")) {
                return Err("typed linked tier marker mismatch accepted".into());
            }
        }
        let mut full = 0;
        let mut short_complete = 0;
        let mut short_incomplete = 0;
        let mut normal = None;
        let mut exits = std::collections::BTreeSet::new();
        for ((h, actual), expected) in proof.histories().iter().zip(&runs).zip(schedules) {
            if h.responses != expected {
                return Err("typed exact response catalog differs".into());
            }
            match actual {
                HeapMapModelRun::Complete(actual) => {
                    let status = actual.elf.exit;
                    exits.insert(status);
                    if expected.len() == k {
                        full += 1;
                        if expected.iter().all(|&r| r == Available)
                            && normal.replace(status).is_some()
                        {
                            return Err("duplicate typed normal model history".into());
                        }
                    } else {
                        short_complete += 1;
                    }
                }
                HeapMapModelRun::MissingResponse(_) => {
                    if expected.len() == k {
                        return Err("typed full allocation history is incomplete".into());
                    }
                    short_incomplete += 1;
                }
            }
        }
        if full != 1usize << k
            || short_complete + short_incomplete != (1usize << k) - 1
            || observe(artifact, &vec![Available; k + 1]).is_ok()
        {
            return Err("typed exact full/short history coverage differs".into());
        }
        artifact.check()?;
        if artifact.bytes() != retained {
            return Err("typed retained image bytes differ".into());
        }
        Ok(Self {
            artifact,
            report: HeapMapArtifactReport {
                typed: true,
                max_table_slots: 8,
                max_positive_reserve_sites: k,
                modeled_full_histories: full,
                modeled_short_complete: short_complete,
                modeled_short_incomplete: short_incomplete,
                modeled_normal_status: normal.ok_or("typed normal modeled status missing")?,
                modeled_exit_codes: exits.into_iter().collect(),
            },
        })
    }
    fn publish(self, output: &std::path::Path) -> Result<HeapMapArtifactReport, String> {
        self.artifact.publish_typed_matched(&self, output)?;
        Ok(self.report)
    }
}

pub(crate) fn build_typed_selected(
    classified: ClassifiedMapProof,
    source: &str,
    output: &std::path::Path,
) -> Result<HeapMapArtifactReport, String> {
    let output = crate::typed_sequence::destination(output)?;
    let selected = SelectedTypedMapInputs::new(classified, source)?;
    let parent = output
        .parent()
        .ok_or("typed map destination lacks parent")?;
    let directory = tempfile::tempdir_in(parent).map_err(|e| e.to_string())?;
    let artifact = link_typed_heap_map_selected_in(&selected, directory)?;
    TypedModelMatched::check(&selected, &artifact)?.publish(&output)
}

// Only these two exact sources can construct the separate physical token.
// Neither a caller-supplied source nor a pre-existing typed image can do so.
#[cfg(test)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum FixedTypedMapNativeKind {
    Status,
    Payload,
}
#[cfg(test)]
impl FixedTypedMapNativeKind {
    fn source(self) -> &'static str {
        match self {
            Self::Status => STATUS,
            Self::Payload => PAYLOAD,
        }
    }
    pub(crate) fn normal(self) -> u8 {
        match self {
            Self::Status => 1,
            Self::Payload => 73,
        }
    }
    fn returned(self, responses: &[ReserveResponse]) -> u64 {
        match self {
            Self::Status => u64::from(responses[0] == Available),
            Self::Payload => {
                if responses[1] == Available {
                    73
                } else {
                    0
                }
            }
        }
    }
}

#[cfg(test)]
pub(crate) struct FixedTypedMapPreflight {
    kind: FixedTypedMapNativeKind,
    artifact: LinkedTypedHeapMap,
}
#[cfg(test)]
impl FixedTypedMapPreflight {
    pub(crate) fn kind(&self) -> FixedTypedMapNativeKind {
        self.kind
    }
    pub(crate) fn artifact(&self) -> &LinkedTypedHeapMap {
        &self.artifact
    }
}

#[cfg(test)]
pub(crate) fn prepare_fixed_typed_physical(
    kind: FixedTypedMapNativeKind,
) -> Result<FixedTypedMapPreflight, String> {
    let proof = verify_typed(kind.source()).map_err(|e| format!("fixed typed map proof: {e:?}"))?;
    let graph = proof.graph();
    if graph.source() != kind.source()
        || graph.tier() != graph::HeapMapTier::Slots8
        || graph.sites().len() != 15
        || graph.positive_reserve_sites() != 3
        || proof.histories().len() != 15
        || proof.references().len() != 15
    {
        return Err("fixed typed map exact source/profile/coverage differs".into());
    }
    let artifact = link_typed_heap_map(&proof)?;
    if artifact.is_typed_public_candidate() {
        return Err("fixed typed physical artifact acquired publication authority".into());
    }
    let retained = artifact.bytes().to_vec();
    let runs = match_all(&proof, &artifact)?;
    // Enumerate the expected complete and shorter schedules independently;
    // matching counts alone would allow repeated/omitted histories.
    let schedules = (0..=3).flat_map(|len| {
        (0..(1 << len)).map(move |mask| {
            (0..len)
                .map(|bit| {
                    if mask & (1 << bit) == 0 {
                        Available
                    } else {
                        Denied
                    }
                })
                .collect::<Vec<_>>()
        })
    });
    let mut complete = 0;
    let mut missing = 0;
    let mut normal = 0;
    if runs.len() != 15 {
        return Err("fixed typed map decoded history count differs".into());
    }
    for ((h, actual), expected) in proof.histories().iter().zip(&runs).zip(schedules) {
        if h.responses != expected {
            return Err("fixed typed map response schedule differs".into());
        }
        match actual {
            HeapMapModelRun::Complete(actual) => {
                if expected.len() != 3
                    || actual.allocations_consumed != 3
                    || actual.unused_allocations != 0
                    || actual.elf.exit_arg != kind.returned(&expected)
                    || u64::from(actual.elf.exit) != actual.elf.exit_arg
                {
                    return Err("fixed typed map exact full history literal differs".into());
                }
                complete += 1;
                if expected == [Available, Available, Available] {
                    if actual.elf.exit != kind.normal() {
                        return Err("fixed typed map normal literal differs".into());
                    }
                    normal += 1;
                }
            }
            HeapMapModelRun::MissingResponse(actual) => {
                if expected.len() >= 3
                    || actual.allocations_consumed != expected.len()
                    || actual.site != [2, 3, 9][expected.len()]
                {
                    return Err("fixed typed map exact short history literal differs".into());
                }
                missing += 1;
            }
        }
        artifact.check()?;
        if artifact.bytes() != retained.as_slice() {
            return Err("fixed typed map original bytes changed".into());
        }
    }
    if (complete, missing, normal) != (8, 7, 1) {
        return Err("fixed typed map exact full/short/normal coverage differs".into());
    }
    artifact.check()?;
    Ok(FixedTypedMapPreflight { kind, artifact })
}

#[cfg(test)]
fn fixture(
    source: &str,
    returned: impl Fn(&[ReserveResponse]) -> u64,
) -> (
    VerifiedTypedHeapMap,
    LinkedTypedHeapMap,
    Vec<HeapMapModelRun>,
) {
    let proof = verify_typed(source).unwrap();
    let linked = link_typed_heap_map(&proof).unwrap();
    let runs = match_all(&proof, &linked).unwrap();
    assert_eq!(runs.len(), 15);
    let mut complete = 0;
    for (h, run) in proof.histories().iter().zip(&runs) {
        match run {
            HeapMapModelRun::Complete(actual) => {
                complete += 1;
                assert_eq!(h.responses.len(), 3);
                assert_eq!(actual.elf.exit_arg, returned(&h.responses));
            }
            HeapMapModelRun::MissingResponse(actual) => {
                assert_eq!(h.responses.len(), actual.allocations_consumed);
                assert_eq!(
                    actual.site,
                    match h.responses.len() {
                        0 => 2,
                        1 => 3,
                        2 => 9,
                        _ => panic!("missing full typed schedule"),
                    }
                );
            }
        }
    }
    assert_eq!(complete, 8);
    (proof, linked, runs)
}

#[test]
fn typed_map_i16_bool_collision_peer_and_status_all_exact_decoded_histories() {
    let (_, linked, _) = fixture(STATUS, |responses| u64::from(responses[0] == Available));
    linked.check().unwrap();
}

#[test]
fn typed_map_u8_i16_negative_payload_and_u8_return_all_exact_decoded_histories() {
    let (_, linked, _) = fixture(
        PAYLOAD,
        |responses| if responses[1] == Available { 73 } else { 0 },
    );
    linked.check().unwrap();
}

#[test]
fn typed_map_rejects_relabelled_source_plan_stale_bits_and_return() {
    let (proof, image, runs) = fixture(STATUS, |responses| u64::from(responses[0] == Available));
    let different = verify_typed(&STATUS.replace("cast::<u8>(41)", "cast::<u8>(42)")).unwrap();
    assert!(check_link_binding(&different, &image).is_err());
    let index = proof
        .histories()
        .iter()
        .position(|h| h.responses == [Available, Available, Available])
        .unwrap();
    let h = &proof.histories()[index];
    let reference = &proof.references()[index];
    let actual = &runs[index];
    let compare = |plan: &HeapMapPlan, actual: &HeapMapModelRun| {
        compare_decoded(proof.graph(), plan, h, reference, actual)
    };
    let mut plan = image.plan().clone();
    plan.sites[7].owner = 1;
    assert!(compare(&plan, actual).is_err());

    let mut wrong_types = proof.graph().owner_types().to_vec();
    wrong_types[0] = CollectionType::Map {
        key: ScalarKind::U8,
        value: ScalarKind::Bool,
    };
    wrong_types[2] = wrong_types[0];
    assert!(
        check_canonical_observation(
            &wrong_types,
            proof.graph().return_kind(),
            image.plan(),
            actual
        )
        .is_err()
    );

    let HeapMapModelRun::Complete(original) = actual else {
        panic!("expected full history")
    };
    let mut changed = original.clone();
    changed.elf.exit_arg = 0;
    changed.elf.exit = 0;
    assert!(compare(image.plan(), &HeapMapModelRun::Complete(changed)).is_err());

    // The removed key -1 is still initialized in a vacant 24-byte row
    // until the successful rehash. Forge its bool value lane to 2.
    let mut changed = original.clone();
    let row = changed.operations[7]
        .after
        .iter_mut()
        .flat_map(|m| m.bytes.as_chunks_mut::<24>().0)
        .find(|row| row[..8] == 0u64.to_le_bytes() && row[8..16] == 65535u64.to_le_bytes())
        .unwrap();
    row[16..24].copy_from_slice(&2u64.to_le_bytes());
    let changed = HeapMapModelRun::Complete(changed);
    assert!(
        check_canonical_observation(
            proof.graph().owner_types(),
            proof.graph().return_kind(),
            image.plan(),
            &changed
        )
        .is_err()
    );
    assert!(compare(image.plan(), &changed).is_err());

    let mut changed = original.clone();
    changed.operations[7].offset ^= 1;
    assert!(compare(image.plan(), &HeapMapModelRun::Complete(changed)).is_err());

    // An actual missing response must remain a missing reserve, with the
    // original exact site and unmodified pre-allocation state.
    let HeapMapModelRun::MissingResponse(missing) = &runs[0] else {
        panic!("expected short prefix")
    };
    let mut altered = missing.clone();
    altered.requested_bytes += graph::SLOT_BYTES;
    assert!(
        compare_decoded(
            proof.graph(),
            image.plan(),
            &proof.histories()[0],
            &proof.references()[0],
            &HeapMapModelRun::MissingResponse(altered)
        )
        .is_err()
    );
    image.check().unwrap();
}

#[test]
fn typed_map_rejects_bad_contract_coercion_and_full_width_exit_before_link() {
    for changed in [
        STATUS.replace("result == cast::<u64>(0) || ", ""),
        STATUS.replace("cast::<i16>(-1)", "cast::<u8>(1)"),
        STATUS.replace("HashMap<i16,bool> = a", "HashMap<u64,bool> = a"),
        PAYLOAD.replace("MapLookupResult<i16>", "MapLookupResult<u64>"),
    ] {
        assert!(verify_typed(&changed).is_err(), "{changed}");
    }
    let signed = PAYLOAD
        .replace("main() -> u8", "main() -> i16")
        .replace(
            "result == cast::<u8>(0) || result == cast::<u8>(73)",
            "result == cast::<i16>(0) || result == cast::<i16>(-32767)",
        )
        .replace("return peer.value;", "return found.value;");
    let p = verify_typed(&signed).unwrap();
    assert!(link_typed_heap_map(&p).is_err());
    let oversized =
        "#[verified] fn main() -> u64 effects [Alloc] ensures { result == cast::<u64>(256) } {
        let mut m: HashMap<u8,bool> = map_empty(); map_drop(m); return cast::<u64>(256);
    }";
    assert!(link_typed_heap_map(&verify_typed(oversized).unwrap()).is_err());
}

#[cfg(test)]
const PUBLIC_STATUS: &str = include_str!("../tests/fixtures/public_typed_heap_map_status.rb");
#[cfg(test)]
const PUBLIC_PAYLOAD: &str = include_str!("../tests/fixtures/public_typed_heap_map_payload.rb");

#[test]
fn typed_selected_public_same_retained_image_model_only() {
    use std::{
        fs,
        os::unix::fs::{MetadataExt, PermissionsExt},
    };
    for (source, k, normal) in [(PUBLIC_STATUS, 1, 1), (PUBLIC_PAYLOAD, 2, 91)] {
        let dir = tempfile::tempdir().unwrap();
        let out = dir.path().join("out");
        let classified = rable_logic::heap_map_proof::verify_classified(source).unwrap();
        let selected = SelectedTypedMapInputs::new(classified, source).unwrap();
        let private = link_typed_heap_map(selected.proof()).unwrap();
        assert!(TypedModelMatched::check(&selected, &private).is_err());
        let artifact =
            link_typed_heap_map_selected_in(&selected, tempfile::tempdir_in(dir.path()).unwrap())
                .unwrap();
        let initial = fs::metadata(artifact.private_path()).unwrap();
        let retained = artifact.bytes().to_vec();
        let matched = TypedModelMatched::check(&selected, &artifact).unwrap();
        let report = matched.publish(&out).unwrap();
        assert!(report.typed);
        assert_eq!(report.max_table_slots, 8);
        assert_eq!(report.modeled_full_histories, 1usize << k);
        assert_eq!(
            report.modeled_short_complete + report.modeled_short_incomplete,
            (1usize << k) - 1
        );
        assert_eq!(report.modeled_normal_status, normal);
        assert_eq!(report.modeled_exit_codes, [0, normal]);
        let actual = fs::metadata(&out).unwrap();
        assert_eq!((actual.dev(), actual.ino()), (initial.dev(), initial.ino()));
        assert_eq!(actual.permissions().mode() & 0o7777, 0o500);
        drop(artifact);
        assert_eq!(fs::metadata(&out).unwrap().nlink(), 1);
        assert_eq!(fs::read(&out).unwrap(), retained);
        assert!(crate::heap_map_gate::build_heap_map_elf(source, &out).is_err());
        assert_eq!(fs::read(&out).unwrap(), retained);
    }
}

#[test]
fn typed_selected_public_rejects_mixed_false_and_changed_artifact_without_launch() {
    use std::fs;
    let dir = tempfile::tempdir().unwrap();
    let out = dir.path().join("out");
    for invalid in [
        PUBLIC_STATUS.replace(
            "result==cast::<u64>(0) || result==cast::<u64>(1)",
            "result==cast::<u64>(0)",
        ),
        PUBLIC_STATUS.replace("HashMap<bool,i16>", "HashMap<bool,u8>"),
        PUBLIC_STATUS.replace("MapPutResult<i16>", "MapPutResult"),
        PUBLIC_STATUS.replace("&mut m,2", "&mut m,16"),
        PUBLIC_PAYLOAD.replace(
            "map_get(&moved,cast::<i16>(-1))",
            "map_get(&moved,cast::<u64>(1))",
        ),
        PUBLIC_PAYLOAD.replace("map_drop(moved);", ""),
    ] {
        assert!(crate::heap_map_gate::build_heap_map_elf(&invalid, &out).is_err());
        assert!(!out.exists());
    }
    let selected = SelectedTypedMapInputs::new(
        rable_logic::heap_map_proof::verify_classified(PUBLIC_STATUS).unwrap(),
        PUBLIC_STATUS,
    )
    .unwrap();
    let changed = format!("\n{PUBLIC_STATUS}");
    let changed = SelectedTypedMapInputs::new(
        rable_logic::heap_map_proof::verify_classified(&changed).unwrap(),
        &changed,
    )
    .unwrap();
    let artifact =
        link_typed_heap_map_selected_in(&selected, tempfile::tempdir_in(dir.path()).unwrap())
            .unwrap();
    assert!(TypedModelMatched::check(&changed, &artifact).is_err());
    let matched = TypedModelMatched::check(&selected, &artifact).unwrap();
    fs::write(&out, b"late").unwrap();
    assert!(matched.publish(&out).is_err());
    assert_eq!(fs::read(&out).unwrap(), b"late");
    let matched = TypedModelMatched::check(&selected, &artifact).unwrap();
    let original = artifact.private_path().with_file_name("retained-original");
    fs::rename(artifact.private_path(), &original).unwrap();
    fs::copy(&original, artifact.private_path()).unwrap();
    assert_eq!(fs::read(artifact.private_path()).unwrap(), artifact.bytes());
    let out2 = dir.path().join("out2");
    assert!(matched.publish(&out2).is_err());
    assert!(!out2.exists());
}

#[cfg(all(test, unix))]
#[path = "typed_map_own_model.rs"]
mod own_typed_model;
#[cfg(all(test, unix))]
pub(crate) use own_typed_model::{check_own_fixed_typed_map, own_typed_map_catalog};
