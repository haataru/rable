//! Private typed heap-map machine admission tests. This module never launches
//! a generated process, admits a public path, or converts to a legacy Graph.
//! The same held nonexecutable image is decoded for every allocation schedule.
use crate::typed_sequence_kernel::heap_map_fixture::{LinkedTypedHeapMap, link_typed_heap_map};
use rable_logic::heap_map_proof::{
    TypedCompletion, TypedHistory, VerifiedTypedHeapMap, verify_typed,
};
use rable_mir::{
    heap_map_graph::{self as graph, Operation, TypedGraph},
    typed_map_scalar::{CollectionType, ScalarKind},
};
use rable_semantics::{
    HeapMapModelRun, HeapMapOperation as M, HeapMapPlan, HeapMapTier,
    ResourceFixtureAllocation as A, model_closed_heap_map_elf_tier_checked,
    resource_reference::ReserveResponse::{self, Available, Denied},
    typed_heap_map_bridge::{TypedEvaluation, compare_typed_machine},
    typed_heap_map_observation::check_canonical_observation,
};

const STATUS: &str = include_str!("heap_map_gate_fixtures/typed_i16_bool_peer.rb");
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

// Only these two exact sources can construct the separate physical token.
// Neither a caller-supplied source nor a pre-existing typed image can do so.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum FixedTypedMapNativeKind {
    Status,
    Payload,
}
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

pub(crate) struct FixedTypedMapPreflight {
    kind: FixedTypedMapNativeKind,
    artifact: LinkedTypedHeapMap,
}
impl FixedTypedMapPreflight {
    pub(crate) fn kind(&self) -> FixedTypedMapNativeKind {
        self.kind
    }
    pub(crate) fn artifact(&self) -> &LinkedTypedHeapMap {
        &self.artifact
    }
}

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
