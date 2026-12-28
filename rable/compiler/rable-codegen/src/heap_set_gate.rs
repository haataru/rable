//! Separate explicit bounded Set admission. Exact finite proof and independent
//! typed/raw/byte/decoder evidence on one retained original; never launches a
//! generated process during compilation and never grants raw map authority.
use rable_logic::heap_map_proof::{SetCompletion, SetHistory, VerifiedHeapSet, verify_set};
#[cfg(test)]
use rable_logic::heap_map_proof::{SetProofOutcome, SetProofResult};
#[cfg(test)]
use rable_mir::heap_map_graph::SetOperation;
use rable_mir::{
    heap_map_graph::{self as graph, HeapMapTier},
    typed_map_scalar::Scalar,
};
#[cfg(test)]
use rable_semantics::heap_map_reference::Event;
use rable_semantics::resource_reference::ReserveResponse::{self, Available, Denied};

#[cfg(test)]
const COLLISION: &str = include_str!("heap_map_gate_fixtures/set_i16_bool_collision.rb");
#[cfg(test)]
const REFILL: &str = include_str!("heap_map_gate_fixtures/set_u8_u64_refill.rb");

// Only the two fixed source constants reach this private fixture shell.
#[cfg(test)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum SetFixture {
    Collision,
    Refill,
}
#[cfg(test)]
impl SetFixture {
    fn source(self) -> &'static str {
        match self {
            Self::Collision => COLLISION,
            Self::Refill => REFILL,
        }
    }
    fn operations(self) -> usize {
        match self {
            Self::Collision => 18,
            Self::Refill => 16,
        }
    }
    fn missing_sites(self) -> [usize; 3] {
        match self {
            Self::Collision => [2, 3, 12],
            Self::Refill => [2, 3, 10],
        }
    }
    fn expected_return(self, responses: &[ReserveResponse]) -> Scalar {
        match self {
            Self::Collision => Scalar::U64(if responses[0] == Available { 1 } else { 2 }),
            Self::Refill => Scalar::Bool(responses[0] == Available),
        }
    }
    pub(crate) fn normal(self) -> u8 {
        match self {
            Self::Collision | Self::Refill => 1,
        }
    }
}

#[cfg(test)]
fn prepare_fixed(kind: SetFixture) -> Result<VerifiedHeapSet, String> {
    let proof = verify_set(kind.source()).map_err(|e| format!("fixed set proof: {e:?}"))?;
    let graph = proof.graph();
    if graph.source() != kind.source()
        || graph.tier() != HeapMapTier::Slots8
        || graph.sites().len() != kind.operations()
        || graph.positive_reserve_sites() != 3
        || proof.histories().len() != 15
        || proof.references().len() != 15
    {
        return Err("fixed set source or history extent differs".into());
    }
    // Independently enumerate every response vector and fixed literal result.
    let schedules = (0..=3).flat_map(|len| {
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
    let mut complete = 0;
    for (h, expected) in proof.histories().iter().zip(schedules) {
        if h.responses != expected || h.consumed != expected.len() || h.unused != 0 {
            return Err("fixed set schedule differs".into());
        }
        match h.completion {
            SetCompletion::Returned(ret)
                if expected.len() == 3 && ret == kind.expected_return(&expected) =>
            {
                if h.steps.len() != kind.operations()
                    || !h.final_state.owners.is_empty()
                    || h.final_state.witnesses.len() != 2
                {
                    return Err("fixed set cleanup differs".into());
                }
                complete += 1;
            }
            SetCompletion::MissingResponse {
                site,
                owner,
                target,
            } if expected.len() < 3 && site == kind.missing_sites()[expected.len()] => {
                if site != h.steps.len()
                    || !matches!(graph.sites()[site].operation,SetOperation::Reserve {owner: actual_owner, target: actual_target, ..} if owner == actual_owner && target == actual_target)
                {
                    return Err("fixed set missing reserve differs".into());
                }
            }
            _ => return Err("fixed set result or response boundary differs".into()),
        }
        if h.steps.iter().any(|s| {
            s.before
                .owners
                .iter()
                .chain(&s.after.owners)
                .any(|o| o.slots.iter().any(|s| s.value.is_some()))
        }) {
            return Err("fixed set neutral lane differs".into());
        }
    }
    if complete != 8 {
        return Err("fixed set full history count differs".into());
    }
    Ok(proof)
}
#[cfg(test)]
fn normal(proof: &VerifiedHeapSet) -> &SetHistory {
    proof
        .histories()
        .iter()
        .find(|h| h.responses == [Available, Available, Available])
        .unwrap()
}
#[cfg(test)]
fn assert_read_only_duplicate(h: &SetHistory, site: usize, dest: usize) {
    let s = &h.steps[site];
    assert_eq!(
        s.outcome,
        SetProofOutcome::Result {
            dest,
            result: SetProofResult::InsertStatus(1)
        }
    );
    assert_eq!(s.before, s.after);
    assert!(!s.events.is_empty());
    assert!(
        s.events
            .iter()
            .all(|e| matches!(e, Event::Lane { write: false, .. }))
    );
}

#[test]
fn private_set_fixed_source_exact_proof_and_reference_histories_without_launch() {
    let p = prepare_fixed(SetFixture::Collision).unwrap();
    let h = normal(&p);
    assert_read_only_duplicate(h, 6, 4);
    assert_eq!(
        h.steps[7].outcome,
        SetProofOutcome::Result {
            dest: 5,
            result: SetProofResult::InsertStatus(2)
        }
    );
    assert_eq!(h.steps[7].before, h.steps[7].after);
    assert_eq!(
        h.steps[8].outcome,
        SetProofOutcome::Result {
            dest: 6,
            result: SetProofResult::ContainsPresent(false)
        }
    );
    assert_eq!(
        h.steps[9].outcome,
        SetProofOutcome::Result {
            dest: 7,
            result: SetProofResult::RemovePresent(true)
        }
    );
    assert_eq!(
        h.steps[10].outcome,
        SetProofOutcome::Result {
            dest: 8,
            result: SetProofResult::ContainsPresent(true)
        }
    );
    assert_eq!(h.steps[9].after.owners[0].slots[1].key, Scalar::I16(-1));
    assert!(!h.steps[9].after.owners[0].slots[1].occupied);
    assert_eq!(h.steps[12].before.owners[1], h.steps[12].after.owners[1]);
    let denied = p
        .histories()
        .iter()
        .find(|h| h.responses == [Available, Available, Denied])
        .unwrap();
    assert_eq!(denied.steps[12].before, denied.steps[12].after);

    let p = prepare_fixed(SetFixture::Refill).unwrap();
    let h = normal(&p);
    assert_read_only_duplicate(h, 6, 4);
    assert_eq!(
        h.steps[7].outcome,
        SetProofOutcome::Result {
            dest: 5,
            result: SetProofResult::RemovePresent(true)
        }
    );
    assert_eq!(
        h.steps[8].outcome,
        SetProofOutcome::Result {
            dest: 6,
            result: SetProofResult::ContainsPresent(false)
        }
    );
    assert_eq!(
        h.steps[9].outcome,
        SetProofOutcome::Result {
            dest: 7,
            result: SetProofResult::InsertStatus(0)
        }
    );
    assert_eq!(h.steps[10].before.owners[1], h.steps[10].after.owners[1]);
    assert_eq!(
        h.steps[12].outcome,
        SetProofOutcome::Result {
            dest: 9,
            result: SetProofResult::ContainsPresent(true)
        }
    );
}

#[cfg(test)]
use crate::typed_sequence_kernel::heap_map_fixture::link_heap_set;
use crate::typed_sequence_kernel::heap_map_fixture::{LinkedHeapSet, link_heap_set_selected_in};
#[cfg(test)]
use rable_semantics::{HeapMapEvent, HeapSetKeyKind};
use rable_semantics::{
    HeapMapMode, HeapMapModelRun, HeapMapTier as ModelTier, ResourceFixtureAllocation as A,
    heap_set_comparison::{compare_set_catalog, compare_set_machine},
    model_closed_heap_map_elf_tier_checked, model_closed_heap_set_elf_checked,
};
const FUEL: u64 = 1_000_000;

fn proof_return(history: &SetHistory) -> Option<Scalar> {
    match history.completion {
        SetCompletion::Returned(ret) => Some(ret),
        SetCompletion::MissingResponse { .. } => None,
    }
}
fn check_binding(proof: &VerifiedHeapSet, artifact: &LinkedHeapSet) -> Result<(), String> {
    if proof.graph() != artifact.graph() {
        return Err("set retained graph/source identity differs".into());
    }
    artifact.check()?;
    compare_set_catalog(proof.graph(), artifact.plan())
        .map_err(|e| format!("set source/plan: {e:?}"))
}
fn observe(
    artifact: &LinkedHeapSet,
    responses: &[ReserveResponse],
) -> Result<HeapMapModelRun, String> {
    if responses.len() > artifact.graph().positive_reserve_sites() {
        return Err("set allocation schedule outside source catalog".into());
    }
    let choices: Vec<_> = responses
        .iter()
        .map(|r| match r {
            Available => A::Available,
            Denied => A::Denied,
        })
        .collect();
    model_closed_heap_set_elf_checked(artifact.bytes(), FUEL, artifact.plan(), &choices)
}
fn match_all(
    proof: &VerifiedHeapSet,
    artifact: &LinkedHeapSet,
) -> Result<Vec<HeapMapModelRun>, String> {
    check_binding(proof, artifact)?;
    let k = proof.graph().positive_reserve_sites();
    if k > graph::MAX_POSITIVE_RESERVE_SITES
        || proof.histories().len() != (1usize << (k + 1)) - 1
        || proof.references().len() != proof.histories().len()
    {
        return Err("set proof/ref extent differs".into());
    }
    let retained = artifact.bytes().to_vec();
    // The identical linked original can never acquire Map ABI authority.
    for tier in [
        ModelTier::Slots8,
        ModelTier::Slots16,
        ModelTier::Slots64,
        ModelTier::Slots256,
        ModelTier::Slots4096,
    ] {
        if model_closed_heap_map_elf_tier_checked(
            artifact.bytes(),
            FUEL,
            &artifact.plan().plan,
            &[],
            tier,
        )
        .is_ok()
        {
            return Err("set ELF acquired map mode".into());
        }
    }
    let mut runs = Vec::new();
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
    for ((h, expected), schedule) in proof
        .histories()
        .iter()
        .zip(proof.references())
        .zip(schedules)
    {
        if h.responses != schedule {
            return Err("set exact response catalog differs".into());
        }
        artifact.check()?;
        let actual = observe(artifact, &h.responses)?;
        compare_set_machine(
            proof.graph(),
            &h.responses,
            expected,
            proof_return(h),
            artifact.plan(),
            &actual,
        )
        .map_err(|e| format!("set exact decoded comparison: {e:?}"))?;
        artifact.check()?;
        if artifact.bytes() != retained {
            return Err("set retained original bytes differ".into());
        }
        runs.push(actual);
    }
    if observe(artifact, &vec![Available; k + 1]).is_ok() {
        return Err("set overlong response accepted".into());
    }
    Ok(runs)
}

/// Selected proof token minted only from an exact source in this gate.
/// A private proof or relabelled Map image cannot be supplied by a caller.
pub(crate) struct SelectedSetInputs {
    proof: VerifiedHeapSet,
}
impl SelectedSetInputs {
    pub(crate) fn proof(&self) -> &VerifiedHeapSet {
        &self.proof
    }
    fn new(source: &str) -> Result<Self, String> {
        let proof = verify_set(source).map_err(|e| format!("set proof: {e:?}"))?;
        let graph = proof.graph();
        let k = graph.positive_reserve_sites();
        if graph.source() != source
            || graph.tier() != HeapMapTier::Slots8
            || k > graph::MAX_POSITIVE_RESERVE_SITES
            || proof.histories().len() != (1usize << (k + 1)) - 1
            || proof.histories().len() != proof.references().len()
        {
            return Err("selected set source/tier/proof coverage differs".into());
        }
        Ok(Self { proof })
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HeapSetArtifactReport {
    pub max_table_slots: u64,
    pub max_positive_reserve_sites: usize,
    pub modeled_full_histories: usize,
    pub modeled_short_complete: usize,
    pub modeled_short_incomplete: usize,
    pub modeled_normal_status: u8,
    pub modeled_exit_codes: Vec<u8>,
}

/// Publication token for the exact linked Set image only. Its constructor
/// invokes the complete independent raw/typed/byte and decoded comparison.
pub(crate) struct ModelMatchedSet<'a> {
    artifact: &'a LinkedHeapSet,
    report: HeapSetArtifactReport,
}
impl<'a> ModelMatchedSet<'a> {
    pub(crate) fn artifact(&self) -> &'a LinkedHeapSet {
        self.artifact
    }
    fn check(selected: &SelectedSetInputs, artifact: &'a LinkedHeapSet) -> Result<Self, String> {
        if !artifact.is_set_public_candidate() {
            return Err("private set image cannot publish".into());
        }
        let proof = selected.proof();
        check_binding(proof, artifact)?;
        let k = proof.graph().positive_reserve_sites();
        let runs = match_all(proof, artifact)?;
        let (mut full, mut short_complete, mut short_incomplete) = (0, 0, 0);
        let mut normal = None;
        let mut exits = std::collections::BTreeSet::new();
        for (h, actual) in proof.histories().iter().zip(runs) {
            match actual {
                HeapMapModelRun::Complete(actual) => {
                    if actual.mode != HeapMapMode::Set || actual.tier != ModelTier::Slots8 {
                        return Err("selected set complete mode differs".into());
                    }
                    let code = actual.elf.exit;
                    exits.insert(code);
                    if h.responses.len() == k {
                        full += 1;
                        if h.responses.iter().all(|&r| r == Available)
                            && normal.replace(code).is_some()
                        {
                            return Err("duplicate set normal history".into());
                        }
                    } else {
                        short_complete += 1;
                    }
                }
                HeapMapModelRun::MissingResponse(actual) => {
                    if h.responses.len() == k
                        || actual.mode != HeapMapMode::Set
                        || actual.tier != ModelTier::Slots8
                    {
                        return Err("selected set missing history differs".into());
                    }
                    short_incomplete += 1;
                }
            }
        }
        if full != 1usize << k || short_complete + short_incomplete != (1usize << k) - 1 {
            return Err("selected set full/short coverage differs".into());
        }
        artifact.check()?;
        Ok(Self {
            artifact,
            report: HeapSetArtifactReport {
                max_table_slots: 8,
                max_positive_reserve_sites: k,
                modeled_full_histories: full,
                modeled_short_complete: short_complete,
                modeled_short_incomplete: short_incomplete,
                modeled_normal_status: normal.ok_or("set normal modeled status missing")?,
                modeled_exit_codes: exits.into_iter().collect(),
            },
        })
    }
    fn publish(self, output: &std::path::Path) -> Result<HeapSetArtifactReport, String> {
        self.artifact.publish_set_matched(&self, output)?;
        Ok(self.report)
    }
}

/// Explicit bounded Set build, no fallback to another profile and never run
/// a generated process during compilation. Retained image is published only
/// after all finite complete and shorter model histories agree exactly.
pub fn build_heap_set_elf(
    source: &str,
    output: &std::path::Path,
) -> Result<HeapSetArtifactReport, String> {
    let output = crate::typed_sequence::destination(output)?;
    let selected = SelectedSetInputs::new(source)?;
    let parent = output.parent().ok_or("set destination lacks parent")?;
    let directory = tempfile::tempdir_in(parent).map_err(|e| e.to_string())?;
    let artifact = link_heap_set_selected_in(&selected, directory)?;
    ModelMatchedSet::check(&selected, &artifact)?.publish(&output)
}
#[cfg(test)]
fn checked_fixed_set_artifact(kind: SetFixture) -> Result<(LinkedHeapSet, (usize, usize)), String> {
    let proof = prepare_fixed(kind)?;
    let artifact = link_heap_set(&proof)?;
    if artifact.is_set_public_candidate() {
        return Err("fixed set artifact acquired publication authority".into());
    }
    let retained = artifact.bytes().to_vec();
    let runs = match_all(&proof, &artifact)?;
    let mut counts = (0, 0);
    let mut normal = 0;
    if runs.len() != 15 {
        return Err("fixed set decoded history extent differs".into());
    }
    for (h, actual) in proof.histories().iter().zip(runs) {
        match actual {
            HeapMapModelRun::Complete(actual) => {
                if h.responses.len() != 3 {
                    return Err("fixed set short history unexpectedly completed".into());
                }
                let expected = proof
                    .graph()
                    .return_kind()
                    .encode(kind.expected_return(&h.responses))
                    .map_err(|e| format!("fixed set literal return: {e:?}"))?;
                if actual.mode != HeapMapMode::Set
                    || actual.tier != ModelTier::Slots8
                    || actual.elf.exit_arg != expected
                    || u64::from(actual.elf.exit) != expected
                    || actual.allocations_consumed != 3
                    || actual.unused_allocations != 0
                {
                    return Err("fixed set complete literal history differs".into());
                }
                if h.responses == [Available, Available, Available] {
                    let duplicate = actual
                        .operations
                        .get(6)
                        .ok_or("fixed set duplicate site missing")?;
                    if actual.elf.exit != kind.normal()
                        || duplicate.events.is_empty()
                        || !duplicate
                            .events
                            .iter()
                            .all(|e| matches!(e, HeapMapEvent::Access { write: false, .. }))
                    {
                        return Err("fixed set normal exit/duplicate read differs".into());
                    }
                    normal += 1;
                }
                counts.0 += 1;
            }
            HeapMapModelRun::MissingResponse(actual) => {
                if h.responses.len() >= 3
                    || actual.mode != HeapMapMode::Set
                    || actual.tier != ModelTier::Slots8
                    || actual.site as usize != kind.missing_sites()[h.responses.len()]
                    || actual.allocations_consumed != h.responses.len()
                {
                    return Err("fixed set short missing history differs".into());
                }
                counts.1 += 1;
            }
        }
        artifact.check()?;
        if artifact.bytes() != retained.as_slice() {
            return Err("fixed set retained original bytes differ".into());
        }
    }
    if counts != (8, 7) || normal != 1 {
        return Err("fixed set exact full/short/normal coverage differs".into());
    }
    artifact.check()?;
    Ok((artifact, counts))
}

#[test]
fn private_set_fixed_source_exact_same_image_all_decoded_histories_without_launch() {
    let mut counts = (0, 0);
    for kind in [SetFixture::Collision, SetFixture::Refill] {
        let (_, observed) = checked_fixed_set_artifact(kind).unwrap();
        counts.0 += observed.0;
        counts.1 += observed.1;
    }
    assert_eq!(counts, (16, 14));
}

// Separate fixed-source physical token. No caller-supplied source or already
// linked artifact can manufacture it. The shared model regression above uses
// exactly the same proof/reference/byte/decoder gate before returning the
// original nonexecutable image.
#[cfg(test)]
pub(crate) struct FixedSetPreflight {
    kind: SetFixture,
    artifact: LinkedHeapSet,
}
#[cfg(test)]
impl FixedSetPreflight {
    pub(crate) fn kind(&self) -> SetFixture {
        self.kind
    }
    pub(crate) fn artifact(&self) -> &LinkedHeapSet {
        &self.artifact
    }
}

#[cfg(test)]
pub(crate) fn prepare_fixed_set_physical(kind: SetFixture) -> Result<FixedSetPreflight, String> {
    let (artifact, counts) = checked_fixed_set_artifact(kind)?;
    if counts != (8, 7)
        || artifact.graph().source() != kind.source()
        || artifact.is_set_public_candidate()
    {
        return Err("fixed set exact private preflight differs".into());
    }
    artifact.check()?;
    Ok(FixedSetPreflight { kind, artifact })
}

#[test]
fn private_set_rejects_relabelled_source_mode_role_or_tampered_actual_without_launch() {
    let proof = prepare_fixed(SetFixture::Collision).unwrap();
    let artifact = link_heap_set(&proof).unwrap();
    let runs = match_all(&proof, &artifact).unwrap();
    let changed = verify_set(&format!("\n{COLLISION}")).unwrap();
    assert!(check_binding(&changed, &artifact).is_err());
    let index = proof
        .histories()
        .iter()
        .position(|h| h.responses == [Available, Available, Available])
        .unwrap();
    let h = &proof.histories()[index];
    let r = &proof.references()[index];
    let actual = &runs[index];
    let compare = |plan: &rable_semantics::HeapSetPlan, actual: &HeapMapModelRun| {
        compare_set_machine(
            proof.graph(),
            &h.responses,
            r,
            proof_return(h),
            plan,
            actual,
        )
    };
    let mut wrong = artifact.plan().clone();
    wrong.owner_keys[0] = HeapSetKeyKind::U8;
    assert!(compare(&wrong, actual).is_err());
    let mut wrong = artifact.plan().clone();
    wrong.plan.sites[6].value = Some(wrong.plan.sites[6].status.unwrap() + 1);
    assert!(compare(&wrong, actual).is_err());
    let mut wrong = artifact.plan().clone();
    wrong.plan.sites[6].operation = rable_semantics::HeapMapOperation::Put;
    assert!(compare(&wrong, actual).is_err());
    let HeapMapModelRun::Complete(normal) = actual else {
        panic!("expected complete set fixture");
    };
    let mut changed = normal.clone();
    changed.mode = HeapMapMode::Map;
    assert!(compare(artifact.plan(), &HeapMapModelRun::Complete(changed)).is_err());
    let mut changed = normal.clone();
    changed.tier = ModelTier::Slots4096;
    assert!(compare(artifact.plan(), &HeapMapModelRun::Complete(changed)).is_err());
    let mut changed = normal.clone();
    changed.operations[6].result[1] = 1;
    assert!(compare(artifact.plan(), &HeapMapModelRun::Complete(changed)).is_err());
    let mut changed = normal.clone();
    let first = changed.operations[6].events.first_mut().unwrap();
    let HeapMapEvent::Access { write, .. } = first else {
        panic!("duplicate must read");
    };
    *write = true;
    assert!(compare(artifact.plan(), &HeapMapModelRun::Complete(changed)).is_err());
    let mut changed = normal.clone();
    changed.operations[6].offset ^= 1;
    assert!(compare(artifact.plan(), &HeapMapModelRun::Complete(changed)).is_err());
    let mut changed = normal.clone();
    // A vacant stale lane still has a zero neutral payload. Corrupt it.
    let row = changed.operations[9]
        .after
        .iter_mut()
        .flat_map(|m| m.bytes.as_chunks_mut::<24>().0)
        .find(|row| row[0..8] == 0u64.to_le_bytes() && row[8..16] == 65535u64.to_le_bytes())
        .unwrap();
    row[16] = 1;
    assert!(compare(artifact.plan(), &HeapMapModelRun::Complete(changed)).is_err());
    let HeapMapModelRun::MissingResponse(missing) = &runs[0] else {
        panic!("expected missing");
    };
    let mut changed = missing.clone();
    changed.requested_bytes ^= 1;
    assert!(
        compare_set_machine(
            proof.graph(),
            &proof.histories()[0].responses,
            &proof.references()[0],
            None,
            artifact.plan(),
            &HeapMapModelRun::MissingResponse(changed)
        )
        .is_err()
    );
    artifact.check().unwrap();
}

#[cfg(test)]
const PUBLIC_STATUS: &str = include_str!("../tests/fixtures/public_heap_set_status.rb");
#[cfg(test)]
const PUBLIC_PRESENCE: &str = include_str!("../tests/fixtures/public_heap_set_presence.rb");
#[cfg(test)]
const ZERO: &str = "#[verified] fn main()->bool effects [Alloc] ensures {result==false} {let mut s:HashSet<i16> = set_empty(); let r:SetReserveResult = set_try_reserve(&mut s,0); set_drop(s); return false;}";

#[test]
fn candidate_heap_set_public_model_only_same_retained_image() {
    use std::{
        fs,
        os::unix::fs::{MetadataExt, PermissionsExt},
    };
    // K=2 status includes one short-complete history after reserve(4),
    // reserve(2) no-op. K=1 presence and K=0 zero cover all extents.
    for (source, k, normal, short_complete, short_incomplete, exits) in [
        (PUBLIC_STATUS, 2, 1, 1, 2, vec![1, 2]),
        (PUBLIC_PRESENCE, 1, 1, 0, 1, vec![0, 1]),
        (ZERO, 0, 0, 0, 0, vec![0]),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let out = dir.path().join("out");
        let selected = SelectedSetInputs::new(source).unwrap();
        let private = link_heap_set(selected.proof()).unwrap();
        assert!(ModelMatchedSet::check(&selected, &private).is_err());
        let artifact =
            link_heap_set_selected_in(&selected, tempfile::tempdir_in(dir.path()).unwrap())
                .unwrap();
        let initial = fs::metadata(artifact.private_path()).unwrap();
        let retained = artifact.bytes().to_vec();
        let matched = ModelMatchedSet::check(&selected, &artifact).unwrap();
        let report = matched.publish(&out).unwrap();
        assert_eq!(report.max_table_slots, 8);
        assert_eq!(report.max_positive_reserve_sites, k);
        assert_eq!(report.modeled_full_histories, 1usize << k);
        assert_eq!(report.modeled_short_complete, short_complete);
        assert_eq!(report.modeled_short_incomplete, short_incomplete);
        assert_eq!(report.modeled_normal_status, normal);
        assert_eq!(report.modeled_exit_codes, exits);
        let actual = fs::metadata(&out).unwrap();
        assert_eq!((actual.dev(), actual.ino()), (initial.dev(), initial.ino()));
        assert_eq!(actual.permissions().mode() & 0o7777, 0o500);
        drop(artifact);
        assert_eq!(fs::metadata(&out).unwrap().nlink(), 1);
        assert_eq!(fs::read(&out).unwrap(), retained);
        assert!(build_heap_set_elf(source, &out).is_err());
        assert_eq!(fs::read(&out).unwrap(), retained);
    }
}

#[test]
fn candidate_heap_set_public_rejects_bad_source_mode_and_late_tamper_without_launch() {
    use std::fs;
    let dir = tempfile::tempdir().unwrap();
    let target = dir.path().join("out");
    for source in [
        PUBLIC_STATUS.replace("result==cast::<u64>(1) || result==cast::<u64>(2)","result==cast::<u64>(1)"),
        PUBLIC_STATUS.replace("HashSet<u8>","HashSet<u64>"),
        PUBLIC_STATUS.replace("HashSet<u8>","HashMap<u8,u8>"),
        PUBLIC_STATUS.replace("HashSet<u8>","HashSet<i32>"),
        PUBLIC_STATUS.replace("&mut ids,4","&mut ids,16"),
        PUBLIC_STATUS.replace("set_drop(ids);",""),
        PUBLIC_STATUS.replace("set_contains(&ids,","set_contains(&mut ids,"),
        PUBLIC_PRESENCE.replace("return removed.removed;","return removed.value;"),
        format!("mod hidden;\n{PUBLIC_STATUS}"),
        "#[verified] fn main()->u64 effects [Alloc] ensures {result==0} {let mut m:HashMap<u64,u64> = map_empty(); map_drop(m); return 0;}".to_owned(),
    ]{
        assert!(build_heap_set_elf(&source,&target).is_err(),"{source}");
        assert!(!target.exists());
    }
    let selected = SelectedSetInputs::new(PUBLIC_STATUS).unwrap();
    let changed = SelectedSetInputs::new(&format!("\n{PUBLIC_STATUS}")).unwrap();
    let artifact =
        link_heap_set_selected_in(&selected, tempfile::tempdir_in(dir.path()).unwrap()).unwrap();
    assert!(ModelMatchedSet::check(&changed, &artifact).is_err());
    let matched = ModelMatchedSet::check(&selected, &artifact).unwrap();
    fs::write(&target, b"late").unwrap();
    assert!(matched.publish(&target).is_err());
    assert_eq!(fs::read(&target).unwrap(), b"late");
    let matched = ModelMatchedSet::check(&selected, &artifact).unwrap();
    let old = artifact.private_path().with_file_name("retained-original");
    fs::rename(artifact.private_path(), &old).unwrap();
    fs::copy(&old, artifact.private_path()).unwrap();
    assert_eq!(fs::read(artifact.private_path()).unwrap(), artifact.bytes());
    let next = dir.path().join("next");
    assert!(matched.publish(&next).is_err());
    assert!(!next.exists());
    assert!(crate::heap_map_gate::build_heap_map_elf(PUBLIC_STATUS, &next).is_err());
    assert!(!next.exists());
}

#[cfg(test)]
#[path = "heap_set_own_model.rs"]
mod own_model;
#[cfg(test)]
pub(crate) use own_model::check_own_fixed_set;
