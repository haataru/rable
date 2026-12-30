//! Exact source/independent reference/decoded image admission for the first
//! heap map. Public compilation is model-only; no generated host process.
use crate::heap_map_compare::{
    FUEL, GateInputs, check_altered_machine_history, classify_source, compare_catalog,
    compare_machine_history, compare_observed_extent, decoded_tier, observe,
    prepare_classified_legacy, schedules,
};
#[cfg(test)]
use crate::heap_map_compare::{
    GateHistory, compare_pure, prepare_explicit_fixture as prepare_verified, reference_operation,
    sparse4096_machine_extent,
};
#[cfg(test)]
use rable_logic::heap_map_proof as proof;
use rable_logic::heap_map_proof::VerifiedHeapMap;
use rable_mir::heap_map_graph as graph;
#[cfg(test)]
use rable_mir::heap_map_graph::Graph;
#[cfg(test)]
use rable_semantics::heap_map_reference::{self as reference, Outcome};
use rable_semantics::resource_reference::ReserveResponse::Available;
#[cfg(test)]
use rable_semantics::resource_reference::ReserveResponse::{self, Denied};

#[cfg(test)]
#[derive(Clone, Copy)]
struct Fixture {
    name: &'static str,
    source: &'static str,
    k: usize,
    /// Complete schedules in lexicographic order (D=0, A=1).
    complete_returns: &'static [u64],
}

#[cfg(test)]
const FIXTURES: [Fixture; 4] = [
    Fixture {
        name: "collision_rehash",
        source: include_str!("heap_map_gate_fixtures/collision_rehash.rb"),
        k: 3,
        complete_returns: &[0, 0, 0, 0, 93, 93, 93, 93],
    },
    Fixture {
        name: "peer_move",
        source: include_str!("heap_map_gate_fixtures/peer_move.rb"),
        k: 3,
        complete_returns: &[0, 0, 41, 41, 0, 0, 41, 41],
    },
    Fixture {
        name: "zero_and_noop",
        source: include_str!("heap_map_gate_fixtures/zero_and_noop.rb"),
        k: 2,
        complete_returns: &[0, 0, 0, 0],
    },
    Fixture {
        name: "full_probe_hole",
        source: include_str!("heap_map_gate_fixtures/full_probe_hole.rb"),
        k: 3,
        // Only the third allocation choice makes capacity eight available.
        // The returned previous value of key 55 is 81 iff that growth succeeds.
        complete_returns: &[0, 81, 0, 81, 0, 81, 0, 81],
    },
];

// Shared pure preparation seam for a future public route within the exact
// sealed one-frame source profile. Fixed literal fixtures independently
// check this result below. No emitter, output, or host authority is granted.
// Original fixture and explicit narrow proof preparation stays separate
// from public deterministic source classification.
#[cfg(test)]
fn prepare_source(source: &str) -> Result<GateInputs, String> {
    let verified = proof::verify(source).map_err(|e| format!("map proof: {e:?}"))?;
    prepare_verified(source, verified)
}

/// Only the exact minimum-tier source proof and its independently matched
/// reference histories can construct this token. Explicit with-tier
/// proofs (including artificially wider same-source graphs) do not.
pub(crate) struct SelectedMapInputs {
    inputs: GateInputs,
}
impl SelectedMapInputs {
    pub(crate) fn proof(&self) -> &VerifiedHeapMap {
        &self.inputs.verified
    }
}
#[cfg(test)]
fn prepare_selected(source: &str) -> Result<SelectedMapInputs, String> {
    let verified = proof::verify_minimum_tier(source).map_err(|e| format!("map proof: {e:?}"))?;
    Ok(SelectedMapInputs {
        inputs: prepare_verified(source, verified)?,
    })
}

#[cfg(test)]
fn prepare_pure(fixture: Fixture) -> Result<GateInputs, String> {
    let inputs = prepare_source(fixture.source)?;
    if inputs.verified.graph().positive_reserve_sites() != fixture.k
        || fixture.complete_returns.len() != 1 << fixture.k
    {
        return Err("heap map fixed-source proof coverage mismatch".into());
    }
    // Preserve all independent literal fixture expectations, including
    // consumption and prefix behavior, outside the general pure seam.
    for ((mask, responses), history) in schedules(fixture.k).zip(&inputs.histories) {
        if responses != history.responses {
            return Err("heap map fixture schedule ordering mismatch".into());
        }
        if responses.len() == fixture.k {
            if history.returned != Some(fixture.complete_returns[mask]) {
                return Err(format!(
                    "{} literal full history mismatch: {responses:?}",
                    fixture.name
                ));
            }
        } else {
            let expected_short = if fixture.name == "zero_and_noop" && responses == [Available] {
                Some(0)
            } else {
                None
            };
            if history.returned != expected_short {
                return Err(format!(
                    "{} literal short history mismatch: {responses:?}",
                    fixture.name
                ));
            }
        }
        let consumed = if fixture.name == "zero_and_noop" && responses.first() == Some(&Available) {
            1
        } else {
            responses.len()
        };
        if history.expected.allocations_consumed != consumed {
            return Err("literal fixture response consumption mismatch".into());
        }
    }
    Ok(inputs)
}

#[test]
fn candidate_heap_map_source_preparation_is_exact_and_non_fixture_specific() {
    // Distinct source, no positive allocation sites. Empty schedule is
    // both the sole full schedule and completed; no fake backing exists.
    let no_growth = r#"
#[verified]
fn main()->u64 effects [Alloc] ensures{result==0}{
    let mut m:HashMap<u64,u64> = map_empty();
    let reserved:MapReserveResult=map_try_reserve(&mut m,0);
    map_drop(m);
    return reserved.status;
}
"#;
    let prepared = prepare_source(no_growth).unwrap();
    assert_eq!(prepared.verified.graph().source(), no_growth);
    assert_eq!(prepared.histories.len(), 1);
    assert_eq!(prepared.histories[0].responses, []);
    assert_eq!(prepared.histories[0].returned, Some(0));
    assert_eq!(prepared.histories[0].expected.allocations_consumed, 0);

    let one_growth = no_growth
        .replace("result==0", "result==1 || result==2")
        .replace("&mut m,0", "&mut m,4");
    let prepared = prepare_source(&one_growth).unwrap();
    assert_eq!(prepared.verified.graph().source(), one_growth);
    assert_eq!(prepared.histories.len(), 3);
    assert_eq!(prepared.histories[0].returned, None);
    assert_eq!(prepared.histories[1].responses, [Denied]);
    assert_eq!(prepared.histories[1].returned, Some(2));
    assert_eq!(prepared.histories[2].responses, [Available]);
    assert_eq!(prepared.histories[2].returned, Some(1));
    for malformed in [
        one_growth.replace("result==1 || result==2", "result==1"),
        one_growth.replace("map_drop(m);", ""),
        one_growth.replace("&mut m,4", "&mut m,5"),
        one_growth.replace("HashMap<u64,u64>", "HashMap<u64,u16>"),
        one_growth.replace("effects [Alloc]", "effects [Alloc, Io]"),
    ] {
        assert!(prepare_source(&malformed).is_err());
    }
}

#[test]
fn fixed_heap_map_all_proof_and_independent_reference_histories_agree() {
    let mut count = 0;
    for fixture in FIXTURES {
        let gate = prepare_pure(fixture).unwrap_or_else(|e| panic!("{}: {e}", fixture.name));
        assert_eq!(gate.verified.graph().source(), fixture.source);
        for history in gate.histories {
            assert_eq!(
                history.expected.allocations_consumed + history.expected.unused_allocations,
                history.responses.len()
            );
            assert_eq!(
                history.returned.is_some(),
                history.expected.completion == reference::Completion::Finished
            );
            count += 1;
        }
    }
    assert_eq!(count, 52);
}

#[test]
fn fixed_heap_map_rejects_bad_contract_capacity_and_ownership_before_emission() {
    let source = FIXTURES[0].source;
    let false_contract = source.replace("result==0 || result==93", "result==0");
    assert!(matches!(
        proof::verify(&false_contract),
        Err(proof::ProofError::Refuted { .. })
    ));
    for changed in [
        source.replace("map_try_reserve(&mut m,2)", "map_try_reserve(&mut m,3)"),
        source.replace("map_drop(moved);", ""),
        source.replace("map_get(&moved,3)", "map_get(&m,3)"),
        source.replace("map_drop(moved);", "map_drop(moved); map_drop(moved);"),
        source.replace("HashMap<u64,u64>", "HashMap<u64,u16>"),
        source.replace("map_get(&m,0)", "map_unknown(&m,0)"),
    ] {
        assert!(matches!(
            proof::verify(&changed),
            Err(proof::ProofError::Projection(_))
        ));
    }
}

/// Bounded exact finite model evidence for an emitted one-frame heap map.
/// This does not claim complete OS/allocator refinement or generated host
/// execution during compilation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HeapMapArtifactReport {
    pub typed: bool,
    pub max_table_slots: u64,
    pub max_positive_reserve_sites: usize,
    pub modeled_full_histories: usize,
    pub modeled_short_complete: usize,
    pub modeled_short_incomplete: usize,
    pub modeled_normal_status: u8,
    pub modeled_exit_codes: Vec<u8>,
}

type Linked = crate::typed_sequence_kernel::heap_map_fixture::LinkedHeapMap;

/// Only this module creates a publication token; the emitter itself cannot
/// publish an arbitrary linked image or a fixture that skipped the gate.
pub(crate) struct ModelMatched<'a> {
    artifact: &'a Linked,
    tier: graph::HeapMapTier,
    report: HeapMapArtifactReport,
}

impl<'a> ModelMatched<'a> {
    pub(crate) fn artifact(&self) -> &Linked {
        self.artifact
    }

    pub(crate) fn tier(&self) -> graph::HeapMapTier {
        self.tier
    }

    fn check(selected: &SelectedMapInputs, artifact: &'a Linked) -> Result<Self, String> {
        use rable_semantics::HeapMapModelRun;
        let inputs = &selected.inputs;
        let graph = selected.proof().graph();
        if !artifact.is_public_candidate()
            || artifact.source() != graph.source()
            || artifact.tier() != graph.tier()
        {
            return Err("heap map linked source identity differs from sealed proof".into());
        }
        let k = graph.positive_reserve_sites();
        if graph.sites().len() > graph.tier().max_operations()
            || k > graph.tier().max_positive_reserve_sites()
            || inputs.histories.len() != (1usize << (k + 1)) - 1
        {
            return Err("heap map source schedule extent differs".into());
        }
        artifact.check()?;
        let retained = artifact.bytes().to_vec();
        let plan = artifact.plan();
        compare_catalog(graph, plan)?;
        let mut bad_catalog = plan.clone();
        bad_catalog.sites.swap(0, 1);
        if compare_catalog(graph, &bad_catalog).is_ok() {
            return Err("heap map altered catalog accepted".into());
        }
        // The image must reject every *other* tier marker independently,
        // including a wide image whose operations would fit Slots8.
        for other in [
            graph::HeapMapTier::Slots8,
            graph::HeapMapTier::Slots16,
            graph::HeapMapTier::Slots64,
            graph::HeapMapTier::Slots256,
            graph::HeapMapTier::Slots4096,
        ] {
            if other != graph.tier() {
                let mismatch = rable_semantics::model_closed_heap_map_elf_tier_checked(
                    artifact.bytes(),
                    FUEL,
                    plan,
                    &[],
                    decoded_tier(other),
                );
                if !matches!(mismatch, Err(e) if e.contains("tier marker")) {
                    return Err("heap map cross-tier marker accepted or unexpected error".into());
                }
            }
        }
        let mut full = 0;
        let mut short_complete = 0;
        let mut short_incomplete = 0;
        let mut normal = None;
        let mut exits = std::collections::BTreeSet::new();
        // Compare every full and shorter schedule, on the one held original.
        for ((_, responses), history) in schedules(k).zip(&inputs.histories) {
            if history.responses != responses {
                return Err("heap map schedule differs from exact source coverage".into());
            }
            artifact.check()?;
            if artifact.bytes() != retained.as_slice() {
                return Err("heap map linked bytes changed".into());
            }
            let actual = observe(graph, artifact.bytes(), plan, &responses)?;
            compare_machine_history(graph, plan, history, &actual)?;
            compare_observed_extent(graph, &actual)?;
            artifact.check()?;
            if artifact.bytes() != retained.as_slice() {
                return Err("heap map linked bytes changed".into());
            }
            // Count the exact admitted row first; then challenge the same
            // row in place, restoring each mutation before the next check.
            // Avoid cloning large 4096-slot machine traces.
            match &actual {
                HeapMapModelRun::Complete(observed) => {
                    let status = observed.elf.exit;
                    exits.insert(status);
                    if responses.len() == k {
                        full += 1;
                        if responses.iter().all(|&r| r == Available)
                            && normal.replace(status).is_some()
                        {
                            return Err("heap map duplicate normal schedule".into());
                        }
                    } else {
                        short_complete += 1;
                    }
                }
                HeapMapModelRun::MissingResponse(_) => {
                    if responses.len() == k {
                        return Err("heap map full schedule missing response".into());
                    }
                    short_incomplete += 1;
                }
            }
            check_altered_machine_history(graph, plan, history, actual)?;
        }
        if full != 1usize << k
            || short_complete + short_incomplete != (1usize << k) - 1
            || observe(graph, artifact.bytes(), plan, &vec![Available; k + 1]).is_ok()
        {
            return Err("heap map source-derived history bounds differ".into());
        }
        artifact.check()?;
        if artifact.bytes() != retained.as_slice() {
            return Err("heap map final linked bytes changed".into());
        }
        Ok(Self {
            artifact,
            tier: graph.tier(),
            report: HeapMapArtifactReport {
                typed: false,
                max_table_slots: graph.tier().max_slots(),
                max_positive_reserve_sites: k,
                modeled_full_histories: full,
                modeled_short_complete: short_complete,
                modeled_short_incomplete: short_incomplete,
                modeled_normal_status: normal.ok_or("heap map normal modeled result absent")?,
                modeled_exit_codes: exits.into_iter().collect(),
            },
        })
    }

    fn publish(self, output: &std::path::Path) -> Result<HeapMapArtifactReport, String> {
        self.artifact.publish_matched(&self, output)?;
        Ok(self.report)
    }
}

/// Explicit bounded one-frame heap-map profile. Select exact legacy tier
/// (sparse above 256), or the distinct typed Slots8 proof, from a single
/// parsed source snapshot. No proof/backend fallback or generated process
/// during compilation.
pub fn build_heap_map_elf(
    source: &str,
    output: &std::path::Path,
) -> Result<HeapMapArtifactReport, String> {
    let output = crate::typed_sequence::destination(output)?;
    let classified = classify_source(source)?;
    if classified.typed().is_some() {
        return crate::typed_heap_map_gate::build_typed_selected(classified, source, &output);
    }
    let inputs = SelectedMapInputs {
        inputs: prepare_classified_legacy(source, classified)?,
    };
    let parent = output.parent().ok_or("heap map destination lacks parent")?;
    let dir = tempfile::tempdir_in(parent).map_err(|e| e.to_string())?;
    let artifact =
        crate::typed_sequence_kernel::heap_map_fixture::link_heap_map_selected_in(&inputs, dir)?;
    ModelMatched::check(&inputs, &artifact)?.publish(&output)
}

/// One independent ELF per fixed source, retained non-executable. Every
/// allocation history observes the same linked bytes; no relinking or
/// model-dependent mutation of the image is permitted.
#[test]
fn private_heap_map_exact_same_image_proof_reference_and_decoded_histories() {
    use crate::typed_sequence_kernel::heap_map_fixture::link_heap_map;
    use rable_semantics::HeapMapModelRun;
    let mut complete = 0;
    let mut incomplete = 0;
    for fixture in FIXTURES {
        let inputs = prepare_pure(fixture).unwrap_or_else(|e| panic!("{}: {e}", fixture.name));
        let graph = inputs.verified.graph();
        let artifact =
            link_heap_map(&inputs.verified).unwrap_or_else(|e| panic!("{}: {e}", fixture.name));
        artifact.check().unwrap();
        let retained = artifact.bytes().to_vec();
        let plan = artifact.plan();
        compare_catalog(graph, plan).unwrap();
        let mut bad_catalog = plan.clone();
        bad_catalog.sites.swap(0, 1);
        assert!(compare_catalog(graph, &bad_catalog).is_err());
        for history in &inputs.histories {
            artifact.check().unwrap();
            assert_eq!(artifact.bytes(), retained.as_slice());
            let actual = observe(graph, artifact.bytes(), plan, &history.responses)
                .unwrap_or_else(|e| panic!("{} {:?}: {e}", fixture.name, history.responses));
            compare_machine_history(graph, plan, history, &actual)
                .unwrap_or_else(|e| panic!("{} {:?}: {e}", fixture.name, history.responses));
            artifact.check().unwrap();
            assert_eq!(artifact.bytes(), retained.as_slice());
            match &actual {
                HeapMapModelRun::Complete(observed) => {
                    complete += 1;
                    // Full return width matters even when the process status
                    // would remain identical after low-byte truncation.
                    let mut wrong_exit = observed.clone();
                    wrong_exit.elf.exit_arg ^= 256;
                    assert!(
                        compare_machine_history(
                            graph,
                            plan,
                            history,
                            &HeapMapModelRun::Complete(wrong_exit)
                        )
                        .is_err()
                    );
                    // Exact actual result and allocation trace, not just
                    // terminal status or live-owner count, are binding.
                    let mut wrong_offset = observed.clone();
                    wrong_offset.operations[0].offset ^= 1;
                    assert!(
                        compare_machine_history(
                            graph,
                            plan,
                            history,
                            &HeapMapModelRun::Complete(wrong_offset)
                        )
                        .is_err()
                    );
                    let mut wrong_owner = observed.clone();
                    wrong_owner.operations[0].result[0] = 0;
                    assert!(
                        compare_machine_history(
                            graph,
                            plan,
                            history,
                            &HeapMapModelRun::Complete(wrong_owner)
                        )
                        .is_err()
                    );
                    if let Some(index) = observed
                        .operations
                        .iter()
                        .position(|op| !op.events.is_empty())
                    {
                        let mut wrong_events = observed.clone();
                        wrong_events.operations[index].events.pop();
                        assert!(
                            compare_machine_history(
                                graph,
                                plan,
                                history,
                                &HeapMapModelRun::Complete(wrong_events)
                            )
                            .is_err()
                        );
                    }
                    if let Some(index) = observed
                        .operations
                        .iter()
                        .position(|op| !op.after.is_empty())
                    {
                        let mut wrong_bytes = observed.clone();
                        wrong_bytes.operations[index].after[0].bytes[0] ^= 1;
                        assert!(
                            compare_machine_history(
                                graph,
                                plan,
                                history,
                                &HeapMapModelRun::Complete(wrong_bytes)
                            )
                            .is_err()
                        );
                    }
                }
                HeapMapModelRun::MissingResponse(observed) => {
                    incomplete += 1;
                    let mut wrong_boundary = observed.clone();
                    wrong_boundary.requested_bytes ^= 1;
                    assert!(
                        compare_machine_history(
                            graph,
                            plan,
                            history,
                            &HeapMapModelRun::MissingResponse(wrong_boundary)
                        )
                        .is_err()
                    );
                }
            }
        }
        // Profile-bound schedules cannot be smuggled through a fixture with
        // only two sites by relying on the global three-site machine bound.
        assert!(
            observe(
                graph,
                artifact.bytes(),
                plan,
                &vec![Available; fixture.k + 1]
            )
            .is_err()
        );
        artifact.check().unwrap();
        assert_eq!(artifact.bytes(), retained.as_slice());
    }
    // Three 3-site graphs have 8 complete/7 incomplete histories each.
    // The 2-site graph has 4 full plus one early completion, two misses.
    assert_eq!((complete, incomplete), (29, 23));
}

#[test]
fn fixed_full_probe_has_literal_slot_order_and_previous_value() {
    use rable_semantics::dynamic_map_reference::Entry;
    use rable_semantics::heap_map_reference::Event;
    let fixture = FIXTURES[3];
    let prepared = prepare_pure(fixture).unwrap();
    let row = prepared
        .histories
        .iter()
        .find(|h| h.responses == [Available, Available, Available])
        .unwrap();
    let steps = &row.expected.steps;
    let pair = |status, value| Outcome::Pair { status, value };
    let member = |key, value| Entry {
        occupied: true,
        key,
        value,
    };
    let vacant = Entry::default();
    // These are literal expected states, independent of both finite proof
    // and semantic reference placement algorithms. Four slots wrap from
    // home 3; replacement after deleting MAX must not insert a duplicate.
    assert_eq!(steps[10].outcome, pair(1, 41));
    assert_eq!(
        steps[11].after.owners[0].initialized,
        [member(7, 17), member(15, 31), member(23, 73), member(0, 5)]
    );
    // Rehash ascending original slots. The temp table has all initially
    // zero lanes and the old logical backing generation is retired.
    assert_eq!(
        steps[12].after.owners[0].initialized,
        [
            member(15, 31),
            member(23, 73),
            member(0, 5),
            vacant,
            vacant,
            vacant,
            vacant,
            member(7, 17)
        ]
    );
    assert_eq!(steps[12].after.retired_backings, [0]);
    assert_eq!(steps[12].after.owners[0].backing, Some(2));
    assert_eq!(
        steps[16].after.owners[0].initialized,
        [
            member(15, 31),
            member(23, 73),
            member(0, 5),
            member(31, 51),
            member(39, 61),
            member(47, 71),
            member(55, 81),
            member(7, 17)
        ]
    );
    assert_eq!(steps[17].outcome, pair(2, 0));
    assert_eq!(steps[17].before, steps[17].after);
    // The full probe is eight occupied tag/key reads for lookup followed
    // by eight cyclic vacancy tags. No early stop or hidden write allowed.
    assert_eq!(steps[17].events.len(), 24);
    assert!(
        steps[17]
            .events
            .iter()
            .all(|e| matches!(e, Event::Lane { write: false, .. }))
    );
    assert_eq!(steps[18].outcome, pair(1, 51));
    assert_eq!(steps[19].outcome, pair(1, 81));
    let slots = &steps[19].after.owners[0].initialized;
    assert_eq!(
        slots[3],
        Entry {
            occupied: false,
            key: 31,
            value: 51
        }
    );
    assert_eq!(slots[6], member(55, 99));
    assert_eq!(steps[19].after.owners[0].len, 7);
    assert_eq!(steps[19].after.owners[1], steps[8].after.owners[1]);
    assert_eq!(steps[20].outcome, pair(1, 13));
    assert_eq!(steps[22].outcome, pair(1, 5));
    assert_eq!(steps[23].after.retired_backings, [0, 1, 2]);
    assert!(steps[23].after.owners.is_empty());
    assert_eq!(row.returned, Some(81));
}

// Only the three fixed benign sources can create this process-preflight
// evidence. General graph emitters and ordinary model-only artifacts cannot
// construct it. The retained image is still 0400 throughout this gate.
#[cfg(test)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum FixedMapNativeKind {
    CollisionRehash,
    PeerMove,
    ZeroAndNoop,
}
#[cfg(test)]
impl FixedMapNativeKind {
    fn fixture(self) -> Fixture {
        FIXTURES[match self {
            Self::CollisionRehash => 0,
            Self::PeerMove => 1,
            Self::ZeroAndNoop => 2,
        }]
    }
    pub(crate) fn normal(self) -> u8 {
        match self {
            Self::CollisionRehash => 93,
            Self::PeerMove => 41,
            Self::ZeroAndNoop => 0,
        }
    }
}
#[cfg(test)]
pub(crate) struct FixedMapPreflight {
    kind: FixedMapNativeKind,
    artifact: crate::typed_sequence_kernel::heap_map_fixture::LinkedHeapMap,
}
#[cfg(test)]
impl FixedMapPreflight {
    pub(crate) fn kind(&self) -> FixedMapNativeKind {
        self.kind
    }
    pub(crate) fn artifact(
        &self,
    ) -> &crate::typed_sequence_kernel::heap_map_fixture::LinkedHeapMap {
        &self.artifact
    }
}
#[cfg(test)]
pub(crate) fn prepare_fixed_physical(
    kind: FixedMapNativeKind,
) -> Result<FixedMapPreflight, String> {
    use crate::typed_sequence_kernel::heap_map_fixture::link_heap_map;
    use rable_semantics::HeapMapModelRun;
    let fixture = kind.fixture();
    if fixture.complete_returns.last().copied() != Some(u64::from(kind.normal())) {
        return Err("fixed map normal literal differs".into());
    }
    let inputs = prepare_pure(fixture)?;
    let graph = inputs.verified.graph();
    let artifact = link_heap_map(&inputs.verified)?;
    artifact.check()?;
    let retained = artifact.bytes().to_vec();
    let plan = artifact.plan();
    compare_catalog(graph, plan)?;
    let mut bad_catalog = plan.clone();
    bad_catalog.sites.swap(0, 1);
    if compare_catalog(graph, &bad_catalog).is_ok() {
        return Err("map altered source catalog accepted".into());
    }
    let (mut complete, mut incomplete, mut normal) = (0, 0, false);
    for history in &inputs.histories {
        artifact.check()?;
        if artifact.bytes() != retained.as_slice() {
            return Err("map preflight linked bytes changed".into());
        }
        let actual = observe(graph, artifact.bytes(), plan, &history.responses)?;
        compare_machine_history(graph, plan, history, &actual)?;
        artifact.check()?;
        if artifact.bytes() != retained.as_slice() {
            return Err("map preflight linked bytes changed".into());
        }
        match actual {
            HeapMapModelRun::Complete(observed) => {
                complete += 1;
                // Independently check the full RAX exit argument and exact
                // observed token, event chronology and backing bytes.
                let mut wrong_exit = observed.clone();
                wrong_exit.elf.exit_arg ^= 256;
                if compare_machine_history(
                    graph,
                    plan,
                    history,
                    &HeapMapModelRun::Complete(wrong_exit),
                )
                .is_ok()
                {
                    return Err("map altered full exit accepted".into());
                }
                let mut wrong_offset = observed.clone();
                wrong_offset.operations[0].offset ^= 1;
                if compare_machine_history(
                    graph,
                    plan,
                    history,
                    &HeapMapModelRun::Complete(wrong_offset),
                )
                .is_ok()
                {
                    return Err("map altered operation offset accepted".into());
                }
                let mut wrong_owner = observed.clone();
                wrong_owner.operations[0].result[0] = 0;
                if compare_machine_history(
                    graph,
                    plan,
                    history,
                    &HeapMapModelRun::Complete(wrong_owner),
                )
                .is_ok()
                {
                    return Err("map altered owner result accepted".into());
                }
                if let Some(i) = observed
                    .operations
                    .iter()
                    .position(|op| !op.events.is_empty())
                {
                    let mut wrong = observed.clone();
                    wrong.operations[i].events.pop();
                    if compare_machine_history(
                        graph,
                        plan,
                        history,
                        &HeapMapModelRun::Complete(wrong),
                    )
                    .is_ok()
                    {
                        return Err("map missing event accepted".into());
                    }
                }
                if let Some(i) = observed
                    .operations
                    .iter()
                    .position(|op| !op.after.is_empty())
                {
                    let mut wrong = observed.clone();
                    wrong.operations[i].after[0].bytes[0] ^= 1;
                    if compare_machine_history(
                        graph,
                        plan,
                        history,
                        &HeapMapModelRun::Complete(wrong),
                    )
                    .is_ok()
                    {
                        return Err("map altered table bytes accepted".into());
                    }
                }
                if history.responses.len() == fixture.k
                    && history.responses.iter().all(|&r| r == Available)
                {
                    if normal
                        || observed.elf.exit_arg != u64::from(kind.normal())
                        || observed.elf.exit != kind.normal()
                    {
                        return Err("map ordinary native preflight result differs".into());
                    }
                    normal = true;
                }
            }
            HeapMapModelRun::MissingResponse(observed) => {
                incomplete += 1;
                let mut wrong = observed.clone();
                wrong.requested_bytes ^= 1;
                if compare_machine_history(
                    graph,
                    plan,
                    history,
                    &HeapMapModelRun::MissingResponse(wrong),
                )
                .is_ok()
                {
                    return Err("map altered missing-response boundary accepted".into());
                }
            }
        }
    }
    let counts = match kind {
        FixedMapNativeKind::ZeroAndNoop => (5, 2),
        _ => (8, 7),
    };
    if !normal
        || (complete, incomplete) != counts
        || complete + incomplete != (1usize << (fixture.k + 1)) - 1
    {
        return Err("map exact fixed history coverage differs".into());
    }
    if observe(
        graph,
        artifact.bytes(),
        plan,
        &vec![Available; fixture.k + 1],
    )
    .is_ok()
    {
        return Err("map excessive schedule accepted".into());
    }
    artifact.check()?;
    if artifact.bytes() != retained.as_slice() {
        return Err("map final fixed image differs".into());
    }
    Ok(FixedMapPreflight { kind, artifact })
}

#[cfg(test)]
const PUBLIC_COLLISION: &str = include_str!("../tests/fixtures/public_heap_map_collision.rb");
#[cfg(test)]
const PUBLIC_RETRY: &str = include_str!("../tests/fixtures/public_heap_map_retry.rb");

#[test]
fn candidate_heap_map_model_only_publication_without_launch() {
    use std::{
        fs,
        os::unix::fs::{MetadataExt, PermissionsExt},
    };
    for (source, k, normal, short_complete, short_incomplete) in
        [(PUBLIC_COLLISION, 1, 37, 0, 1), (PUBLIC_RETRY, 2, 11, 1, 2)]
    {
        let dir = tempfile::tempdir().unwrap();
        let target = dir.path().join("published");
        let inputs = prepare_selected(source).unwrap();
        let scratch = tempfile::tempdir_in(dir.path()).unwrap();
        let artifact = crate::typed_sequence_kernel::heap_map_fixture::link_heap_map_selected_in(
            &inputs, scratch,
        )
        .unwrap();
        // Exact backward compatibility: the old explicit Slots8 linker
        // and the new selected path produce identical bytes without a tier
        // marker. Neither generated program is launched.
        let legacy = prepare_source(source).unwrap();
        let legacy_artifact = crate::typed_sequence_kernel::heap_map_fixture::link_heap_map_in(
            &legacy.verified,
            tempfile::tempdir_in(dir.path()).unwrap(),
        )
        .unwrap();
        assert_eq!(legacy_artifact.bytes(), artifact.bytes());
        assert_eq!(artifact.tier(), graph::HeapMapTier::Slots8);
        let matched = ModelMatched::check(&inputs, &artifact).unwrap();
        let before = fs::metadata(artifact.private_path()).unwrap();
        let bytes = artifact.bytes().to_vec();
        let report = matched.publish(&target).unwrap();
        assert_eq!(report.max_table_slots, 8);
        assert_eq!(report.max_positive_reserve_sites, k);
        assert_eq!(report.modeled_full_histories, 1 << k);
        assert_eq!(report.modeled_short_complete, short_complete);
        assert_eq!(report.modeled_short_incomplete, short_incomplete);
        assert_eq!(report.modeled_normal_status, normal);
        assert_eq!(report.modeled_exit_codes, [0, normal]);
        let after = fs::metadata(&target).unwrap();
        assert_eq!((after.dev(), after.ino()), (before.dev(), before.ino()));
        assert_eq!(after.permissions().mode() & 0o7777, 0o500);
        assert_eq!(fs::read(&target).unwrap(), bytes);
        drop(artifact);
        assert_eq!(fs::metadata(&target).unwrap().nlink(), 1);
        assert!(build_heap_map_elf(source, &target).is_err());
        assert_eq!(fs::read(&target).unwrap(), bytes);
        assert!(bytes.starts_with(b"\x7fELF"));
    }
}

#[test]
fn candidate_heap_map_rejects_bad_source_and_output_without_launch() {
    use std::fs;
    let dir = tempfile::tempdir().unwrap();
    let target = dir.path().join("out");
    for source in [
        PUBLIC_COLLISION.replace("result==0 || result==37", "result==0"),
        PUBLIC_COLLISION.replace("HashMap<u64,u64>", "HashMap<u64,u8>"),
        PUBLIC_COLLISION.replace("map_get(&moved,8)", "map_get(&readings,8)"),
        PUBLIC_COLLISION.replace("map_drop(moved);", ""),
        PUBLIC_COLLISION.replace("map_drop(moved);", "map_drop(moved); map_drop(moved);"),
        PUBLIC_COLLISION.replace("effects [Alloc]", "effects [Alloc, Io]"),
        PUBLIC_COLLISION.replace("map_drop(moved);", "if true {map_drop(moved);}"),
    ] {
        assert!(build_heap_map_elf(&source, &target).is_err());
        assert!(!target.exists());
    }
    fs::write(&target, b"preserve").unwrap();
    assert!(build_heap_map_elf(PUBLIC_COLLISION, &target).is_err());
    assert_eq!(fs::read(&target).unwrap(), b"preserve");
    let missing = dir.path().join("missing");
    let link = dir.path().join("dangling");
    std::os::unix::fs::symlink(&missing, &link).unwrap();
    assert!(build_heap_map_elf(PUBLIC_COLLISION, &link).is_err());
    assert!(fs::symlink_metadata(&link).unwrap().is_symlink());
    assert!(!missing.exists());
}

#[test]
fn candidate_heap_map_rejects_changed_original_source_and_late_occupant() {
    use std::fs;
    let dir = tempfile::tempdir().unwrap();
    let target = dir.path().join("out");
    let inputs = prepare_selected(PUBLIC_COLLISION).unwrap();
    let artifact = crate::typed_sequence_kernel::heap_map_fixture::link_heap_map_selected_in(
        &inputs,
        tempfile::tempdir_in(dir.path()).unwrap(),
    )
    .unwrap();
    // Different exact source, same operation graph and outcomes: cannot
    // reuse the old retained artifact as if compiled from new bytes.
    let altered = prepare_selected(&format!("\n{PUBLIC_COLLISION}")).unwrap();
    assert!(ModelMatched::check(&altered, &artifact).is_err());
    let matched = ModelMatched::check(&inputs, &artifact).unwrap();
    fs::write(&target, b"late occupant").unwrap();
    assert!(matched.publish(&target).is_err());
    assert_eq!(fs::read(&target).unwrap(), b"late occupant");
    let target2 = dir.path().join("other");
    let matched = ModelMatched::check(&inputs, &artifact).unwrap();
    let original = artifact.private_path().with_file_name("previous");
    fs::rename(artifact.private_path(), &original).unwrap();
    fs::copy(&original, artifact.private_path()).unwrap();
    assert_eq!(fs::read(artifact.private_path()).unwrap(), artifact.bytes());
    assert!(matched.publish(&target2).is_err());
    assert!(!target2.exists());
}

#[cfg(test)]
use graph::HeapMapTier::{Slots8, Slots16, Slots64, Slots256};

#[cfg(test)]
#[derive(Clone, Copy)]
struct WideFixture {
    fixture: Fixture,
    tier: graph::HeapMapTier,
    operations: usize,
}

#[cfg(test)]
const WIDE_FIXTURES: [WideFixture; 3] = [
    WideFixture {
        fixture: Fixture {
            name: "wide_collision16",
            source: include_str!("heap_map_gate_fixtures/wide_collision16.rb"),
            k: 2,
            complete_returns: &[0, 116, 116, 116],
        },
        tier: Slots16,
        operations: 25,
    },
    WideFixture {
        fixture: Fixture {
            name: "wide_grow64",
            source: include_str!("heap_map_gate_fixtures/wide_grow64.rb"),
            k: 3,
            complete_returns: &[0, 211, 0, 211, 0, 0, 211, 211],
        },
        tier: Slots64,
        operations: 29,
    },
    WideFixture {
        fixture: Fixture {
            name: "wide_peer64",
            source: include_str!("heap_map_gate_fixtures/wide_peer64.rb"),
            k: 3,
            complete_returns: &[0, 0, 77, 77, 0, 0, 77, 77],
        },
        tier: Slots64,
        operations: 18,
    },
];

#[cfg(test)]
const SLOTS256_FIXTURES: [WideFixture; 2] = [
    WideFixture {
        fixture: Fixture {
            name: "wide_collision256",
            source: include_str!("heap_map_gate_fixtures/wide_collision256.rb"),
            k: 3,
            complete_returns: &[0, 0, 105, 105, 105, 105, 105, 105],
        },
        tier: Slots256,
        operations: 19,
    },
    WideFixture {
        fixture: Fixture {
            name: "wide_peer256",
            source: include_str!("heap_map_gate_fixtures/wide_peer256.rb"),
            k: 3,
            complete_returns: &[0, 0, 77, 77, 0, 0, 77, 77],
        },
        tier: Slots256,
        operations: 21,
    },
];

// This is an independent boundary-work fixture, not a physical fixture.
#[cfg(test)]
const DENSE256: WideFixture = WideFixture {
    fixture: Fixture {
        name: "wide_dense256",
        source: include_str!("heap_map_gate_fixtures/wide_dense256.rb"),
        k: 2,
        complete_returns: &[2, 1, 2, 1],
    },
    tier: Slots256,
    operations: 64,
};

// Literal oracle for completed AND incomplete histories. The return and
// missing-site observations are deliberately not inferred from proof or
// reference state. Consumption includes no-op reserve history differences.
#[cfg(test)]
fn wide_literal(
    w: WideFixture,
    mask: usize,
    responses: &[ReserveResponse],
) -> Result<(Option<u64>, Option<usize>, usize), String> {
    let c = responses.len();
    let f = w.fixture;
    let (returned, missing, used) = match (f.name, responses) {
        ("wide_collision16", []) => (None, Some(1), 0),
        ("wide_collision16", [Denied]) => (None, Some(2), 1),
        ("wide_collision16", [Available]) => (Some(116), None, 1),
        ("wide_collision16", [first, _]) => (
            Some(f.complete_returns[mask]),
            None,
            if *first == Available { 1 } else { 2 },
        ),
        ("wide_grow64", []) => (None, Some(1), 0),
        ("wide_grow64", [Denied]) => (None, Some(2), 1),
        ("wide_grow64", [Available]) => (None, Some(24), 1),
        ("wide_grow64", [Denied, _]) => (None, Some(24), 2),
        ("wide_grow64", [Available, last]) => {
            (Some(if *last == Available { 211 } else { 0 }), None, 2)
        }
        ("wide_grow64", [first, _, _]) => (
            Some(f.complete_returns[mask]),
            None,
            if *first == Available { 2 } else { 3 },
        ),
        ("wide_peer64", []) => (None, Some(2), 0),
        ("wide_peer64", [_]) => (None, Some(3), 1),
        ("wide_peer64", [_, _]) => (None, Some(9), 2),
        ("wide_peer64", [_, _, _]) => (Some(f.complete_returns[mask]), None, 3),
        ("wide_collision256", []) => (None, Some(1), 0),
        ("wide_collision256", [Denied]) => (None, Some(2), 1),
        ("wide_collision256", [Available]) => (None, Some(13), 1),
        ("wide_collision256", [Denied, _]) => (None, Some(13), 2),
        ("wide_collision256", [Available, _]) => (Some(105), None, 2),
        ("wide_collision256", [first, _, _]) => (
            Some(f.complete_returns[mask]),
            None,
            if *first == Available { 2 } else { 3 },
        ),
        ("wide_peer256", []) => (None, Some(2), 0),
        ("wide_peer256", [_]) => (None, Some(3), 1),
        ("wide_peer256", [_, _]) => (None, Some(12), 2),
        ("wide_peer256", [_, _, _]) => (Some(f.complete_returns[mask]), None, 3),
        ("wide_dense256", []) => (None, Some(1), 0),
        ("wide_dense256", [_]) => (None, Some(62), 1),
        ("wide_dense256", [_, _]) => (Some(f.complete_returns[mask]), None, 2),
        _ => {
            return Err(format!(
                "unknown wide fixture history: {} {responses:?}",
                f.name
            ));
        }
    };
    if used > c {
        return Err("wide literal history consumption exceeds schedule".into());
    }
    Ok((returned, missing, used))
}

#[cfg(test)]
fn prepare_wide(w: WideFixture) -> Result<GateInputs, String> {
    let f = w.fixture;
    let verified =
        proof::verify_with_tier(f.source, w.tier).map_err(|e| format!("wide map proof: {e:?}"))?;
    let graph = verified.graph();
    let tier = decoded_tier(w.tier);
    if graph.tier() != w.tier
        || graph.source() != f.source
        || graph.sites().len() != w.operations
        || graph.positive_reserve_sites() != f.k
        || f.complete_returns.len() != 1 << f.k
        || verified.histories().len() != (1 << (f.k + 1)) - 1
        || tier.max_slots() != w.tier.max_slots()
    {
        return Err("wide fixed-source tier or proof coverage mismatch".into());
    }
    let ops: Vec<_> = graph
        .sites()
        .iter()
        .map(|s| reference_operation(s.operation))
        .collect();
    let mut histories = Vec::new();
    for (mask, responses) in schedules(f.k) {
        let mut matches = verified
            .histories()
            .iter()
            .filter(|h| h.responses == responses);
        let h = matches.next().ok_or("missing wide map proof schedule")?;
        if matches.next().is_some() {
            return Err("duplicate wide map proof schedule".into());
        }
        let expected = reference::evaluate_tier(tier, &ops, &responses)
            .map_err(|e| format!("wide map reference: {e:?}"))?;
        let returned = compare_pure(graph, h, &expected)?;
        let (literal_return, missing, consumed) = wide_literal(w, mask, &responses)?;
        let literal_completion = missing.map_or(reference::Completion::Finished, |site| {
            reference::Completion::MissingResponse { site }
        });
        if returned != literal_return
            || expected.completion != literal_completion
            || expected.allocations_consumed != consumed
            || expected.unused_allocations != responses.len() - consumed
        {
            return Err(format!(
                "{} literal history mismatch: {responses:?}",
                f.name
            ));
        }
        histories.push(GateHistory {
            responses,
            expected,
            returned,
        });
    }
    Ok(GateInputs {
        verified,
        histories,
    })
}

#[test]
fn private_wide_heap_map_fixed_literal_proof_and_reference_histories() {
    use rable_semantics::dynamic_map_reference::Entry;
    use rable_semantics::heap_map_reference::Event;
    let pair = |status, value| Outcome::Pair { status, value };
    let member = |key, value| Entry {
        occupied: true,
        key,
        value,
    };
    let mut totals = (0, 0);
    for wide in WIDE_FIXTURES {
        let inputs = prepare_wide(wide).unwrap();
        for row in &inputs.histories {
            if row.returned.is_some() {
                totals.0 += 1;
            } else {
                totals.1 += 1;
            }
        }
        let row = inputs
            .histories
            .iter()
            .find(|h| h.responses == vec![Available; wide.fixture.k])
            .unwrap();
        let steps = &row.expected.steps;
        if wide.fixture.name != "wide_peer64" {
            let mut first = (0..15)
                .map(|i| member(15 + i * 16, 102 + i))
                .collect::<Vec<_>>();
            first.push(member(u64::MAX, 101));
            assert_eq!(steps[18].after.owners[0].initialized, first);
            assert_eq!(steps[19].outcome, pair(2, 0));
            assert_eq!(steps[19].before, steps[19].after);
            assert_eq!(steps[19].events.len(), 48);
            assert!(
                steps[19]
                    .events
                    .iter()
                    .all(|e| matches!(e, Event::Lane { write: false, .. }))
            );
            assert_eq!(steps[20].outcome, pair(1, 101));
            assert_eq!(
                steps[20].after.owners[0].initialized[15],
                Entry {
                    occupied: false,
                    key: u64::MAX,
                    value: 101
                }
            );
            assert_eq!(steps[21].outcome, pair(1, 116));
            assert_eq!(steps[22].outcome, pair(1, 116));
            assert!(matches!(
                steps[22].events.last(),
                Some(Event::Lane {
                    offset: 352,
                    value: 116,
                    write: true,
                    ..
                })
            ));
            first[15] = member(255, 201);
            assert_eq!(steps[23].after.owners[0].initialized, first);
            if wide.tier == Slots64 {
                let mut rehashed = vec![Entry::default(); 64];
                let destination = [15, 31, 47, 63, 16, 32, 48, 0, 17, 33, 49, 1, 18, 34, 50, 2];
                for (e, i) in first.into_iter().zip(destination) {
                    rehashed[i] = e;
                }
                assert_eq!(steps[24].after.owners[0].initialized, rehashed);
                assert!(matches!(
                    steps[24].events.first(),
                    Some(Event::Allocate {
                        bytes: 1536,
                        backing: Some(_)
                    })
                ));
                assert!(matches!(
                    steps[24].events.last(),
                    Some(Event::Release { bytes: 384, .. })
                ));
                assert_eq!(steps[25].outcome, pair(1, 116));
                rehashed[3] = member(511, 211);
                assert_eq!(steps[26].after.owners[0].initialized, rehashed);
                assert_eq!(steps[27].outcome, pair(1, 211));
            }
        } else {
            assert_eq!(steps[9].before.owners[0].initialized.len(), 16);
            assert_eq!(steps[9].before.owners[1].initialized.len(), 64);
            assert_eq!(steps[9].before.owners[1], steps[9].after.owners[1]);
            assert_eq!(steps[9].after.owners[0].initialized[63], member(127, 53));
            assert_eq!(steps[9].after.owners[0].initialized[0], member(63, 51));
            assert!(matches!(
                steps[9].events.first(),
                Some(Event::Allocate {
                    bytes: 1536,
                    backing: Some(_)
                })
            ));
            assert_eq!(steps[13].outcome, pair(1, 77));
            assert_eq!(steps[15].outcome, pair(1, 77));
            assert_eq!(steps[16].outcome, pair(1, 0));
        }
    }
    assert_eq!(totals, (23, 14));
}

#[test]
fn private_wide_heap_map_bad_tier_capacity_and_contract_rejected_before_link() {
    for w in WIDE_FIXTURES {
        assert!(proof::verify(w.fixture.source).is_err());
        let false_source = match w.fixture.name {
            "wide_collision16" => w
                .fixture
                .source
                .replace("result==0 || result==116", "result==0"),
            "wide_grow64" => w
                .fixture
                .source
                .replace("result==0 || result==211", "result==0"),
            _ => w
                .fixture
                .source
                .replace("result==0 || result==77", "result==0"),
        };
        assert!(matches!(
            proof::verify_with_tier(&false_source, w.tier),
            Err(proof::ProofError::Refuted { .. })
        ));
        if w.tier == Slots64 {
            assert!(proof::verify_with_tier(w.fixture.source, Slots16).is_err());
        }
        let original = if w.fixture.name == "wide_peer64" {
            "map_try_reserve(&mut left,16)"
        } else {
            "map_try_reserve(&mut m,16)"
        };
        assert!(w.fixture.source.contains(original));
        for cap in [1, 17, 65, 257, u64::MAX] {
            let changed = w
                .fixture
                .source
                .replace(original, &original.replace(",16)", &format!(",{cap})")));
            assert!(matches!(
                proof::verify_with_tier(&changed, w.tier),
                Err(proof::ProofError::Projection(_))
            ));
        }
    }
}

/// Same exact retained 0400 image gate for model tests and the three fixed
/// physical preflights. No proof input, tier or descriptor supplied by caller
/// can bypass the fixed source's complete allocation history set.
#[cfg(test)]
fn check_wide_artifact(
    w: WideFixture,
    inputs: &GateInputs,
    artifact: &crate::typed_sequence_kernel::heap_map_fixture::LinkedHeapMap,
) -> Result<(usize, usize), String> {
    use rable_semantics::{HeapMapModelRun as Run, model_closed_heap_map_elf_tier_checked};
    let graph = inputs.verified.graph();
    let plan = artifact.plan();
    let tier = decoded_tier(w.tier);
    if graph.source() != w.fixture.source
        || artifact.source() != graph.source()
        || graph.tier() != w.tier
        || artifact.tier() != w.tier
        || inputs.histories.len() != (1usize << (w.fixture.k + 1)) - 1
    {
        return Err("wide map exact source/tier/history extent differs".into());
    }
    artifact.check()?;
    let retained = artifact.bytes().to_vec();
    compare_catalog(graph, plan)?;
    let mut wrong_catalog = plan.clone();
    wrong_catalog.sites.swap(0, 1);
    if compare_catalog(graph, &wrong_catalog).is_ok() {
        return Err("wide map altered catalog accepted".into());
    }
    for other in [Slots8, Slots16, Slots64, Slots256] {
        if other != w.tier {
            let mismatch = model_closed_heap_map_elf_tier_checked(
                artifact.bytes(),
                FUEL,
                plan,
                &[],
                decoded_tier(other),
            );
            if !matches!(mismatch,Err(e) if e.contains("tier marker")) {
                return Err("wide map cross-tier marker accepted or unexpected error".into());
            }
        }
    }
    let (mut complete, mut incomplete, mut normal) = (0, 0, false);
    for ((_, responses), h) in schedules(w.fixture.k).zip(&inputs.histories) {
        if h.responses != responses {
            return Err("wide map exact retained schedule differs".into());
        }
        artifact.check()?;
        if artifact.bytes() != retained.as_slice() {
            return Err("wide map original bytes changed".into());
        }
        let actual = observe(graph, artifact.bytes(), plan, &h.responses)
            .map_err(|e| format!("{} {:?}: {e}", w.fixture.name, h.responses))?;
        compare_machine_history(graph, plan, h, &actual)
            .map_err(|e| format!("{} {:?}: {e}", w.fixture.name, h.responses))?;
        let (ops, actual_tier) = match &actual {
            Run::Complete(o) => (&o.operations, o.tier),
            Run::MissingResponse(o) => (&o.operations, o.tier),
        };
        if actual_tier != tier
            || ops.iter().map(|o| o.events.len()).sum::<usize>()
                > tier
                    .max_total_events()
                    .ok_or("wide map tier event bound absent")?
        {
            return Err("wide map observed tier/event bound differs".into());
        }
        for op in ops {
            if op.events.len() > tier.max_operation_events() {
                return Err("wide map operation event bound exceeded".into());
            }
            for maps in [&op.before, &op.after] {
                if maps.len() > 2
                    || maps
                        .iter()
                        .any(|m| m.bytes.len() as u64 > tier.max_mapping_bytes())
                {
                    return Err("wide map observed physical extent outside tier".into());
                }
            }
        }
        let reject = |wrong: Run| -> Result<(), String> {
            if compare_machine_history(graph, plan, h, &wrong).is_ok() {
                return Err("wide map altered observation accepted".into());
            }
            Ok(())
        };
        match &actual {
            Run::Complete(o) => {
                complete += 1;
                let mut wrong = o.clone();
                wrong.tier = decoded_tier(Slots8);
                reject(Run::Complete(wrong))?;
                let mut wrong = o.clone();
                wrong.elf.exit_arg ^= 256;
                reject(Run::Complete(wrong))?;
                let mut wrong = o.clone();
                wrong.operations[0].offset ^= 1;
                reject(Run::Complete(wrong))?;
                let mut wrong = o.clone();
                wrong.operations[0].result[0] = 0;
                reject(Run::Complete(wrong))?;
                if let Some(i) = o.operations.iter().position(|op| !op.events.is_empty()) {
                    let mut wrong = o.clone();
                    wrong.operations[i].events.pop();
                    reject(Run::Complete(wrong))?;
                }
                if let Some(i) = o.operations.iter().position(|op| !op.after.is_empty()) {
                    let mut wrong = o.clone();
                    wrong.operations[i].after[0].bytes[0] ^= 1;
                    reject(Run::Complete(wrong))?;
                }
                if h.responses.len() == w.fixture.k && h.responses.iter().all(|&r| r == Available) {
                    let expected = *w
                        .fixture
                        .complete_returns
                        .last()
                        .ok_or("wide map literal normal result absent")?;
                    if normal || o.elf.exit_arg != expected || u64::from(o.elf.exit) != expected {
                        return Err("wide map literal normal result differs".into());
                    }
                    if let Some((site, events)) = match w.fixture.name {
                        "wide_collision256" => Some((13, 7_506)),
                        "wide_peer256" => Some((12, 6_762)),
                        "wide_dense256" => Some((62, 24_210)),
                        _ => None,
                    } && o
                        .operations
                        .get(site)
                        .is_none_or(|op| op.events.len() != events)
                    {
                        return Err("wide map literal byte event count differs".into());
                    }
                    normal = true;
                }
            }
            Run::MissingResponse(o) => {
                incomplete += 1;
                let mut wrong = o.clone();
                wrong.tier = decoded_tier(Slots8);
                reject(Run::MissingResponse(wrong))?;
                let mut wrong = o.clone();
                wrong.requested_bytes ^= 1;
                reject(Run::MissingResponse(wrong))?;
                let mut wrong = o.clone();
                wrong.offset ^= 1;
                reject(Run::MissingResponse(wrong))?;
                let mut wrong = o.clone();
                wrong.args[0] ^= 1;
                reject(Run::MissingResponse(wrong))?;
            }
        }
        artifact.check()?;
        if artifact.bytes() != retained.as_slice() {
            return Err("wide map original bytes changed".into());
        }
    }
    if observe(
        graph,
        artifact.bytes(),
        plan,
        &vec![Available; w.fixture.k + 1],
    )
    .is_ok()
    {
        return Err("wide map excess schedule accepted".into());
    }
    let counts = match w.fixture.name {
        "wide_collision16" => (5, 2),
        "wide_grow64" => (10, 5),
        "wide_peer64" => (8, 7),
        "wide_collision256" => (10, 5),
        "wide_peer256" => (8, 7),
        "wide_dense256" => (4, 3),
        _ => return Err("unknown fixed wide map".into()),
    };
    if !normal
        || (complete, incomplete) != counts
        || complete + incomplete != (1usize << (w.fixture.k + 1)) - 1
    {
        return Err("wide map exact fixed history coverage differs".into());
    }
    artifact.check()?;
    if artifact.bytes() != retained.as_slice() {
        return Err("wide map final original bytes changed".into());
    }
    Ok(counts)
}

#[test]
fn private_wide_heap_map_exact_same_image_proof_reference_and_decoded_histories() {
    use crate::typed_sequence_kernel::heap_map_fixture::{link_heap_map, link_heap_map_wide};
    let mut totals = (0, 0);
    for w in WIDE_FIXTURES {
        let inputs = prepare_wide(w).unwrap();
        assert!(link_heap_map(&inputs.verified).is_err());
        let artifact = link_heap_map_wide(&inputs.verified).unwrap();
        let (complete, incomplete) = check_wide_artifact(w, &inputs, &artifact).unwrap();
        totals.0 += complete;
        totals.1 += incomplete;
    }
    assert_eq!(totals, (23, 14));
}

#[test]
fn candidate_heap_map_public_requires_exact_selected_tier_before_publication() {
    use crate::typed_sequence_kernel::heap_map_fixture::{link_heap_map_in, link_heap_map_wide};
    let dir = tempfile::tempdir().unwrap();
    let target = dir.path().join("not-published");
    for w in WIDE_FIXTURES {
        let selected = prepare_selected(w.fixture.source).unwrap();
        assert_eq!(selected.proof().graph().tier(), w.tier);
        let inputs = prepare_wide(w).unwrap();
        assert_eq!(selected.proof().graph(), inputs.verified.graph());
        assert_eq!(selected.proof().histories(), inputs.verified.histories());
        // Explicit raw wider proof still has no narrow public linking
        // authority. A test-only wide image remains a private fixture,
        // even for the exact same source, proof and tier.
        assert!(
            link_heap_map_in(&inputs.verified, tempfile::tempdir_in(dir.path()).unwrap()).is_err()
        );
        let artifact = link_heap_map_wide(&inputs.verified).unwrap();
        assert!(!artifact.is_public_candidate());
        assert!(ModelMatched::check(&selected, &artifact).is_err());
        assert!(!target.exists());
        artifact.check().unwrap();
    }
    // Even identical source whose operations also fit the narrow tier
    // may not reuse a wide-marked artifact for a public narrow proof.
    let narrow = prepare_selected(PUBLIC_COLLISION).unwrap();
    // Compare pre-classifier legacy linking with actual newly classified
    // public build bytes, including every previously selected runtime tier.
    for source in [
        PUBLIC_COLLISION,
        PUBLIC_WIDE16,
        PUBLIC_WIDE64,
        PUBLIC_WIDE256,
    ] {
        let old = prepare_selected(source).unwrap();
        let artifact = crate::typed_sequence_kernel::heap_map_fixture::link_heap_map_selected_in(
            &old,
            tempfile::tempdir_in(dir.path()).unwrap(),
        )
        .unwrap();
        let output = dir.path().join("legacy-identical");
        let report = build_heap_map_elf(source, &output).unwrap();
        assert!(!report.typed);
        assert_eq!(std::fs::read(&output).unwrap(), artifact.bytes());
        std::fs::remove_file(output).unwrap();
    }
    let wide = proof::verify_with_tier(PUBLIC_COLLISION, Slots16).unwrap();
    let artifact = link_heap_map_wide(&wide).unwrap();
    assert_eq!(artifact.source(), narrow.proof().graph().source());
    assert!(ModelMatched::check(&narrow, &artifact).is_err());
    assert!(!target.exists());
    artifact.check().unwrap();
}
// Separate fixed normal Linux preflight evidence; an arbitrary wide graph or
// ordinary model-only linked artifact cannot manufacture this type.
#[cfg(test)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum FixedWideMapNativeKind {
    Collision16,
    Grow64,
    Peer64,
}
#[cfg(test)]
impl FixedWideMapNativeKind {
    fn fixture(self) -> WideFixture {
        WIDE_FIXTURES[match self {
            Self::Collision16 => 0,
            Self::Grow64 => 1,
            Self::Peer64 => 2,
        }]
    }
    pub(crate) fn normal(self) -> u8 {
        match self {
            Self::Collision16 => 116,
            Self::Grow64 => 211,
            Self::Peer64 => 77,
        }
    }
    pub(crate) fn tier(self) -> graph::HeapMapTier {
        match self {
            Self::Collision16 => Slots16,
            Self::Grow64 | Self::Peer64 => Slots64,
        }
    }
}
#[cfg(test)]
pub(crate) struct FixedWideMapPreflight {
    kind: FixedWideMapNativeKind,
    artifact: crate::typed_sequence_kernel::heap_map_fixture::LinkedHeapMap,
}
#[cfg(test)]
impl FixedWideMapPreflight {
    pub(crate) fn kind(&self) -> FixedWideMapNativeKind {
        self.kind
    }
    pub(crate) fn artifact(
        &self,
    ) -> &crate::typed_sequence_kernel::heap_map_fixture::LinkedHeapMap {
        &self.artifact
    }
}
#[cfg(test)]
pub(crate) fn prepare_fixed_wide_physical(
    kind: FixedWideMapNativeKind,
) -> Result<FixedWideMapPreflight, String> {
    use crate::typed_sequence_kernel::heap_map_fixture::{link_heap_map, link_heap_map_wide};
    let w = kind.fixture();
    if w.tier != kind.tier()
        || w.fixture.complete_returns.last().copied() != Some(u64::from(kind.normal()))
    {
        return Err("wide map fixed tier/normal literal differs".into());
    }
    let inputs = prepare_wide(w)?;
    if link_heap_map(&inputs.verified).is_ok() {
        return Err("wide map acquired narrow emitter route".into());
    }
    let artifact = link_heap_map_wide(&inputs.verified)?;
    check_wide_artifact(w, &inputs, &artifact)?;
    artifact.check()?;
    Ok(FixedWideMapPreflight { kind, artifact })
}

// Strictly the two sparse 256-slot fixtures. DENSE256 has no physical kind
// or constructor, and remains model-only.
#[cfg(test)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum FixedSlots256MapNativeKind {
    Collision256,
    Peer256,
}
#[cfg(test)]
impl FixedSlots256MapNativeKind {
    fn fixture(self) -> WideFixture {
        SLOTS256_FIXTURES[match self {
            Self::Collision256 => 0,
            Self::Peer256 => 1,
        }]
    }
    pub(crate) fn normal(self) -> u8 {
        match self {
            Self::Collision256 => 105,
            Self::Peer256 => 77,
        }
    }
    fn counts(self) -> (usize, usize) {
        match self {
            Self::Collision256 => (10, 5),
            Self::Peer256 => (8, 7),
        }
    }
}
#[cfg(test)]
pub(crate) struct FixedSlots256MapPreflight {
    kind: FixedSlots256MapNativeKind,
    artifact: crate::typed_sequence_kernel::heap_map_fixture::LinkedHeapMap,
}
#[cfg(test)]
impl FixedSlots256MapPreflight {
    pub(crate) fn kind(&self) -> FixedSlots256MapNativeKind {
        self.kind
    }
    pub(crate) fn artifact(
        &self,
    ) -> &crate::typed_sequence_kernel::heap_map_fixture::LinkedHeapMap {
        &self.artifact
    }
}
#[cfg(test)]
pub(crate) fn prepare_fixed_slots256_physical(
    kind: FixedSlots256MapNativeKind,
) -> Result<FixedSlots256MapPreflight, String> {
    use crate::typed_sequence_kernel::heap_map_fixture::{link_heap_map, link_heap_map_wide};
    let w = kind.fixture();
    // Both sparse fixtures require exactly three potential positive reserve
    // sites and their literal expected normal exits. No tier/source parameter.
    if w.tier != Slots256
        || w.fixture.k != 3
        || w.fixture.complete_returns.last().copied() != Some(u64::from(kind.normal()))
    {
        return Err("sparse 256 map fixed tier/normal literal differs".into());
    }
    let inputs = prepare_wide(w)?;
    if link_heap_map(&inputs.verified).is_ok() {
        return Err("sparse 256 map acquired legacy route".into());
    }
    // Public minimum source classification is now supported, but this
    // separately prepared fixed physical artifact remains private.
    let selected = prepare_selected(w.fixture.source)?;
    if selected.proof().graph() != inputs.verified.graph()
        || selected.proof().histories() != inputs.verified.histories()
        || selected.proof().graph().tier() != Slots256
    {
        return Err("sparse 256 map selected source, tier or proof differs".into());
    }
    let artifact = link_heap_map_wide(&inputs.verified)?;
    if artifact.is_public_candidate()
        || artifact.tier() != Slots256
        || ModelMatched::check(&selected, &artifact).is_ok()
        || check_wide_artifact(w, &inputs, &artifact)? != kind.counts()
    {
        return Err("sparse 256 map private exact history coverage differs".into());
    }
    artifact.check()?;
    Ok(FixedSlots256MapPreflight { kind, artifact })
}

#[cfg(test)]
const PUBLIC_WIDE16: &str = include_str!("../tests/fixtures/public_heap_map_16.rb");
#[cfg(test)]
const PUBLIC_WIDE64: &str = include_str!("../tests/fixtures/public_heap_map_64.rb");
#[cfg(test)]
const PUBLIC_WIDE256: &str = include_str!("../tests/fixtures/public_heap_map_256.rb");
#[cfg(test)]
const PUBLIC_WIDE4096: &str = include_str!("../tests/fixtures/public_heap_map_4096.rb");

#[test]
fn candidate_heap_map_public_sparse4096_model_only_same_image_publication() {
    use graph::HeapMapTier::Slots4096;
    use std::{
        fs,
        os::unix::fs::{MetadataExt, PermissionsExt},
    };
    let dir = tempfile::tempdir().unwrap();
    let target = dir.path().join("published");
    let selected = prepare_selected(PUBLIC_WIDE4096).unwrap();
    let graph = selected.proof().graph();
    assert_eq!(graph.tier(), Slots4096);
    assert_eq!(graph.sites().len(), 9);
    assert_eq!(graph.positive_reserve_sites(), 2);
    let artifact = crate::typed_sequence_kernel::heap_map_fixture::link_heap_map_selected_in(
        &selected,
        tempfile::tempdir_in(dir.path()).unwrap(),
    )
    .unwrap();
    let initial = fs::metadata(artifact.private_path()).unwrap();
    assert_eq!(initial.permissions().mode() & 0o7777, 0o400);
    let plan = artifact.plan().clone();
    let retained = artifact.bytes().to_vec();
    let matched = ModelMatched::check(&selected, &artifact).unwrap();
    let report = matched.publish(&target).unwrap();
    assert_eq!(report.max_table_slots, 4096);
    assert_eq!(report.max_positive_reserve_sites, 2);
    assert_eq!(report.modeled_full_histories, 4);
    assert_eq!(report.modeled_short_complete, 0);
    assert_eq!(report.modeled_short_incomplete, 3);
    assert_eq!(report.modeled_normal_status, 89);
    assert_eq!(report.modeled_exit_codes, [0, 89]);
    let published = fs::metadata(&target).unwrap();
    assert_eq!(
        (published.dev(), published.ino()),
        (initial.dev(), initial.ino())
    );
    assert_eq!(published.permissions().mode() & 0o7777, 0o500);
    drop(artifact);
    assert_eq!(fs::metadata(&target).unwrap().nlink(), 1);
    let bytes = fs::read(&target).unwrap();
    assert_eq!(bytes, retained);

    // Independent literal oracle for this distinct public source, not a
    // private fixture's evidence. Every positive request consumes one reply.
    for history in &selected.inputs.histories {
        use rable_semantics::HeapMapModelRun as Run;
        let replies = history.responses.as_slice();
        let (returned, missing, peak) = match replies {
            [] => (None, Some(1), 0),
            [Denied] => (None, Some(6), 0),
            [Available] => (None, Some(6), 12_288),
            [Denied, Denied] => (Some(0), None, 0),
            [Denied, Available] => (Some(0), None, 98_304),
            [Available, Denied] => (Some(89), None, 12_288),
            [Available, Available] => (Some(89), None, 110_592),
            _ => panic!("unexpected sparse public schedule"),
        };
        assert_eq!(history.returned, returned);
        assert_eq!(history.expected.allocations_consumed, replies.len());
        assert_eq!(
            history.expected.completion,
            missing.map_or(reference::Completion::Finished, |site| {
                reference::Completion::MissingResponse { site }
            })
        );
        let actual = observe(graph, &bytes, &plan, replies).unwrap();
        compare_machine_history(graph, &plan, history, &actual).unwrap();
        let ops = match &actual {
            Run::Complete(o) => &o.operations,
            Run::MissingResponse(o) => &o.operations,
        };
        assert_eq!(sparse4096_machine_extent(ops).unwrap().0, peak);
    }
    assert!(build_heap_map_elf(PUBLIC_WIDE4096, &target).is_err());
    assert_eq!(fs::read(&target).unwrap(), bytes);
}

#[test]
fn candidate_heap_map_public_sparse4096_rejects_work_capacity_and_bad_source_before_link() {
    let dir = tempfile::tempdir().unwrap();
    let target = dir.path().join("not-published");
    let mut extra = String::new();
    for i in 0..8 {
        use std::fmt::Write;
        writeln!(extra, "let extra{i}:MapLookupResult=map_get(&table,4607);").unwrap();
    }
    extra.push_str("map_drop(table);");
    for source in [
        PUBLIC_WIDE4096.replace("map_drop(table);", &extra),
        PUBLIC_WIDE4096.replace(
            "map_drop(table);",
            "let r:MapReserveResult=map_try_reserve(&mut table,2); map_drop(table);",
        ),
        PUBLIC_WIDE4096.replace("&mut table,4096", "&mut table,4095"),
        PUBLIC_WIDE4096.replace("&mut table,4096", "&mut table,8192"),
        PUBLIC_WIDE4096.replace("&mut table,4096", "&mut table,2048+2048"),
        PUBLIC_WIDE4096.replace("HashMap<u64,u64>", "HashMap<u64,u8>"),
        PUBLIC_WIDE4096.replace("result==0 || result==89", "result==0"),
    ] {
        assert!(prepare_selected(&source).is_err());
        assert!(build_heap_map_elf(&source, &target).is_err());
        assert!(!target.exists());
    }
}

#[test]
fn candidate_heap_map_public_wide_model_only_same_image_publication() {
    use std::{
        fs,
        os::unix::fs::{MetadataExt, PermissionsExt},
    };
    for (source, tier, k, normal, shorter) in [
        (PUBLIC_WIDE16, Slots16, 1, 61, 1),
        (PUBLIC_WIDE64, Slots64, 3, 107, 7),
        (PUBLIC_WIDE256, Slots256, 2, 113, 3),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let target = dir.path().join("published");
        let selected = prepare_selected(source).unwrap();
        assert_eq!(selected.proof().graph().tier(), tier);
        let artifact = crate::typed_sequence_kernel::heap_map_fixture::link_heap_map_selected_in(
            &selected,
            tempfile::tempdir_in(dir.path()).unwrap(),
        )
        .unwrap();
        assert_eq!(artifact.tier(), tier);
        let matched = ModelMatched::check(&selected, &artifact).unwrap();
        let initial = fs::metadata(artifact.private_path()).unwrap();
        let retained = artifact.bytes().to_vec();
        let plan = artifact.plan().clone();
        let report = matched.publish(&target).unwrap();
        assert_eq!(report.max_table_slots, tier.max_slots());
        assert_eq!(report.max_positive_reserve_sites, k);
        assert_eq!(report.modeled_full_histories, 1 << k);
        assert_eq!(report.modeled_short_complete, 0);
        assert_eq!(report.modeled_short_incomplete, shorter);
        assert_eq!(report.modeled_normal_status, normal);
        assert_eq!(report.modeled_exit_codes, [0, normal]);
        let actual = fs::metadata(&target).unwrap();
        assert_eq!((actual.dev(), actual.ino()), (initial.dev(), initial.ino()));
        assert_eq!(actual.permissions().mode() & 0o7777, 0o500);
        drop(artifact);
        assert_eq!(fs::metadata(&target).unwrap().nlink(), 1);
        let bytes = fs::read(&target).unwrap();
        assert_eq!(bytes, retained);
        // Reobserve the exact published bytes through every selected
        // history, not a relink or a process launch.
        for history in &selected.inputs.histories {
            let actual =
                observe(selected.proof().graph(), &bytes, &plan, &history.responses).unwrap();
            compare_machine_history(selected.proof().graph(), &plan, history, &actual).unwrap();
        }
        assert!(build_heap_map_elf(source, &target).is_err());
        assert_eq!(fs::read(&target).unwrap(), bytes);
    }
}

#[test]
fn candidate_heap_map_public_wide_rejects_bad_source_marker_and_late_tamper() {
    use std::fs;
    let dir = tempfile::tempdir().unwrap();
    let target = dir.path().join("out");
    for source in [
        PUBLIC_WIDE16.replace("result==0 || result==61", "result==0"),
        PUBLIC_WIDE16.replace("&mut m,16", "&mut m,17"),
        PUBLIC_WIDE16.replace("&mut m,16", "&mut m,8+8"),
        PUBLIC_WIDE64.replace("&mut table,64", "&mut table,65"),
        PUBLIC_WIDE64.replace("&mut table,64", "&mut table,18446744073709551615"),
        PUBLIC_WIDE64.replace("HashMap<u64,u64>", "HashMap<u8,u64>"),
        PUBLIC_WIDE64.replace("map_drop(table);", ""),
        PUBLIC_WIDE256.replace("result==0 || result==113", "result==0"),
        PUBLIC_WIDE256.replace("&mut measurements,128", "&mut measurements,129"),
        PUBLIC_WIDE256.replace("&mut measurements,256", "&mut measurements,257"),
        PUBLIC_WIDE256.replace("&mut measurements,256", "&mut measurements,128+128"),
        PUBLIC_WIDE256.replace("HashMap<u64,u64>", "HashMap<u8,u64>"),
        PUBLIC_WIDE256.replace("map_drop(result_map);", ""),
    ] {
        assert!(build_heap_map_elf(&source, &target).is_err());
        assert!(!target.exists());
    }
    let previous_selected = prepare_selected(PUBLIC_WIDE16).unwrap();
    let previous_wrong = proof::verify_with_tier(PUBLIC_WIDE16, Slots64).unwrap();
    let previous_wrong =
        crate::typed_sequence_kernel::heap_map_fixture::link_heap_map_wide(&previous_wrong)
            .unwrap();
    assert_eq!(
        previous_wrong.source(),
        previous_selected.proof().graph().source()
    );
    assert!(ModelMatched::check(&previous_selected, &previous_wrong).is_err());
    let selected = prepare_selected(PUBLIC_WIDE256).unwrap();
    // Even identical source, graph and runtime tier are insufficient:
    // an explicitly linked private test image is not a public candidate.
    // The full model gate separately rejects other runtime tier markers.
    let wider = proof::verify_with_tier(PUBLIC_WIDE256, Slots256).unwrap();
    let wrong = crate::typed_sequence_kernel::heap_map_fixture::link_heap_map_wide(&wider).unwrap();
    assert_eq!(wrong.source(), selected.proof().graph().source());
    assert!(ModelMatched::check(&selected, &wrong).is_err());
    let artifact = crate::typed_sequence_kernel::heap_map_fixture::link_heap_map_selected_in(
        &selected,
        tempfile::tempdir_in(dir.path()).unwrap(),
    )
    .unwrap();
    let changed_source = prepare_selected(&format!("\n{PUBLIC_WIDE256}")).unwrap();
    assert!(ModelMatched::check(&changed_source, &artifact).is_err());
    let matched = ModelMatched::check(&selected, &artifact).unwrap();
    fs::write(&target, b"late").unwrap();
    assert!(matched.publish(&target).is_err());
    assert_eq!(fs::read(&target).unwrap(), b"late");
    let target2 = dir.path().join("second");
    let matched = ModelMatched::check(&selected, &artifact).unwrap();
    let previous = artifact.private_path().with_file_name("previous");
    fs::rename(artifact.private_path(), &previous).unwrap();
    fs::copy(&previous, artifact.private_path()).unwrap();
    assert_eq!(fs::read(artifact.private_path()).unwrap(), artifact.bytes());
    assert!(matched.publish(&target2).is_err());
    assert!(!target2.exists());
}

#[test]
fn private_slots256_fixed_literal_sparse_and_maximal_collision_histories() {
    use rable_semantics::dynamic_map_reference::Entry;
    use rable_semantics::heap_map_reference::Event;
    let member = |key, value| Entry {
        occupied: true,
        key,
        value,
    };
    let pair = |status, value| Outcome::Pair { status, value };
    let mut totals = (0, 0);
    for w in SLOTS256_FIXTURES.into_iter().chain([DENSE256]) {
        let inputs = prepare_wide(w).unwrap();
        for row in &inputs.histories {
            if row.returned.is_some() {
                totals.0 += 1;
            } else {
                totals.1 += 1;
            }
        }
        let row = inputs
            .histories
            .iter()
            .find(|h| h.responses == vec![Available; w.fixture.k])
            .unwrap();
        let steps = &row.expected.steps;
        match w.fixture.name {
            "wide_collision256" => {
                let mut old = vec![Entry::default(); 128];
                for (i, key) in [127, 255, 383, 511, 639].into_iter().enumerate() {
                    old[i] = member(key, 102 + i as u64);
                }
                old[127] = member(u64::MAX, 101);
                assert_eq!(steps[8].after.owners[0].initialized, old);
                assert!(steps[2].events.is_empty());
                assert_eq!(steps[9].outcome, pair(1, 101));
                assert_eq!(
                    steps[9].after.owners[0].initialized[127],
                    Entry {
                        occupied: false,
                        key: u64::MAX,
                        value: 101
                    }
                );
                assert_eq!(steps[10].outcome, pair(1, 105));
                assert_eq!(steps[11].outcome, pair(1, 105));
                assert!(matches!(
                    steps[11].events.last(),
                    Some(Event::Lane {
                        offset: 88,
                        value: 105,
                        write: true,
                        ..
                    })
                ));
                old[127] = member(767, 107);
                assert_eq!(steps[12].after.owners[0].initialized, old);
                let mut rehashed = vec![Entry::default(); 256];
                for (i, dst) in [127, 255, 128, 0, 129].into_iter().enumerate() {
                    rehashed[dst] = old[i];
                }
                rehashed[1] = old[127];
                assert_eq!(steps[13].after.owners[0].initialized, rehashed);
                assert_eq!(steps[13].events.len(), 940);
                assert!(matches!(
                    steps[13].events.first(),
                    Some(Event::Allocate {
                        bytes: 6144,
                        backing: Some(_)
                    })
                ));
                assert!(matches!(
                    steps[13].events.last(),
                    Some(Event::Release { bytes: 3072, .. })
                ));
                assert_eq!(steps[14].outcome, pair(1, 105));
                rehashed[2] = member(u64::MAX, 108);
                assert_eq!(steps[15].after.owners[0].initialized, rehashed);
                assert_eq!(steps[16].outcome, pair(1, 108));
                assert_eq!(steps[17].outcome, pair(0, 0));
            }
            "wide_peer256" => {
                let growth = &steps[12];
                assert_eq!(growth.before.owners[0].initialized.len(), 64);
                assert_eq!(growth.before.owners[1].initialized.len(), 256);
                assert_eq!(growth.before.owners[1], growth.after.owners[1]);
                let mut left = vec![Entry::default(); 256];
                left[63] = member(63, 51);
                left[64] = member(319, 53);
                assert_eq!(growth.after.owners[0].initialized, left);
                assert_eq!(growth.events.len(), 847);
                assert!(matches!(
                    growth.events.first(),
                    Some(Event::Allocate {
                        bytes: 6144,
                        backing: Some(_)
                    })
                ));
                assert!(matches!(
                    growth.events.last(),
                    Some(Event::Release { bytes: 1536, .. })
                ));
                assert_eq!(steps[13].outcome, pair(1, 53));
                assert_eq!(steps[14].outcome, pair(1, 79));
                assert_eq!(steps[16].outcome, pair(1, 77));
                assert_eq!(steps[18].outcome, pair(1, 77));
                assert_eq!(steps[19].outcome, pair(1, 0));
            }
            "wide_dense256" => {
                assert_eq!(steps.len(), 64);
                let growth = &steps[62];
                let mut old = vec![Entry::default(); 128];
                old[127] = member(255, 1);
                for (i, slot) in old[..59].iter_mut().enumerate() {
                    *slot = member(511 + 256 * i as u64, 2 + i as u64);
                }
                assert_eq!(growth.before.owners[0].initialized, old);
                let mut next = vec![Entry::default(); 256];
                next[255] = old[0];
                next[..58].copy_from_slice(&old[1..59]);
                next[58] = old[127];
                assert_eq!(growth.after.owners[0].initialized, next);
                assert_eq!(growth.events.len(), 3028);
                assert_eq!(
                    growth
                        .events
                        .iter()
                        .map(|event| {
                            if matches!(event, Event::Lane { .. }) {
                                8
                            } else {
                                1
                            }
                        })
                        .sum::<usize>(),
                    24_210
                );
                assert_eq!(growth.outcome, pair(1, 0));
            }
            _ => panic!("unexpected Slots256 fixture"),
        }
    }
    assert_eq!(totals, (22, 15));
}

#[test]
fn private_slots256_sparse_exact_same_retained_image_all_histories() {
    use crate::typed_sequence_kernel::heap_map_fixture::{link_heap_map, link_heap_map_wide};
    let mut totals = (0, 0);
    for w in SLOTS256_FIXTURES {
        let inputs = prepare_wide(w).unwrap();
        assert!(link_heap_map(&inputs.verified).is_err());
        let artifact = link_heap_map_wide(&inputs.verified).unwrap();
        assert!(!artifact.is_public_candidate());
        let (complete, incomplete) = check_wide_artifact(w, &inputs, &artifact).unwrap();
        totals.0 += complete;
        totals.1 += incomplete;
    }
    assert_eq!(totals, (18, 12));
}

#[test]
fn private_slots256_dense_collision_exact_byte_work_boundary_model_only() {
    use crate::typed_sequence_kernel::heap_map_fixture::link_heap_map_wide;
    let inputs = prepare_wide(DENSE256).unwrap();
    let artifact = link_heap_map_wide(&inputs.verified).unwrap();
    assert!(!artifact.is_public_candidate());
    assert_eq!(
        check_wide_artifact(DENSE256, &inputs, &artifact).unwrap(),
        (4, 3)
    );
}

#[test]
fn private_slots256_refuses_public_and_wrong_tier_or_contract_without_launch() {
    use crate::typed_sequence_kernel::heap_map_fixture::{link_heap_map_in, link_heap_map_wide};
    let dir = tempfile::tempdir().unwrap();
    let target = dir.path().join("not-published");
    for w in SLOTS256_FIXTURES.into_iter().chain([DENSE256]) {
        for tier in [Slots8, Slots16, Slots64] {
            assert!(proof::verify_with_tier(w.fixture.source, tier).is_err());
        }
        let selected = prepare_selected(w.fixture.source).unwrap();
        assert_eq!(selected.proof().graph().tier(), Slots256);
        let inputs = prepare_wide(w).unwrap();
        // An explicitly linked private image is deliberately not public,
        // even at the exact same source, selected tier and verified graph.
        let private = link_heap_map_wide(&inputs.verified).unwrap();
        assert_eq!(private.source(), selected.proof().graph().source());
        assert_eq!(private.tier(), selected.proof().graph().tier());
        assert!(!private.is_public_candidate());
        assert!(ModelMatched::check(&selected, &private).is_err());
        assert!(!target.exists());
        assert!(
            link_heap_map_in(&inputs.verified, tempfile::tempdir_in(dir.path()).unwrap()).is_err()
        );
        let (clause, false_clause) = match w.fixture.name {
            "wide_collision256" => ("result==0 || result==105", "result==0"),
            "wide_peer256" => ("result==0 || result==77", "result==0"),
            _ => ("result==1 || result==2", "result==0"),
        };
        let invalid = w.fixture.source.replace(clause, false_clause);
        assert!(matches!(
            proof::verify_with_tier(&invalid, Slots256),
            Err(proof::ProofError::Refuted { .. })
        ));
        let original = if w.fixture.name == "wide_peer256" {
            "map_try_reserve(&mut left,64)"
        } else {
            "map_try_reserve(&mut m,128)"
        };
        assert!(w.fixture.source.contains(original));
        for cap in [1, 65, 129, 257, u64::MAX] {
            let replaced = if w.fixture.name == "wide_peer256" {
                original.replace(",64)", &format!(",{cap})"))
            } else {
                original.replace(",128)", &format!(",{cap})"))
            };
            let invalid = w.fixture.source.replace(original, &replaced);
            assert!(matches!(
                proof::verify_with_tier(&invalid, Slots256),
                Err(proof::ProofError::Projection(_))
            ));
        }
    }
    let public = prepare_selected(PUBLIC_WIDE64).unwrap();
    let wider = proof::verify_with_tier(PUBLIC_WIDE64, Slots256).unwrap();
    let private = link_heap_map_wide(&wider).unwrap();
    assert_eq!(private.source(), public.proof().graph().source());
    assert!(!private.is_public_candidate());
    assert!(ModelMatched::check(&public, &private).is_err());
    assert!(!target.exists());
    private.check().unwrap();
}

// Private sparse 4096-slot gates. A single test visits all histories serially,
// retaining only one decoded and one independent reference row at a time.
// Only the two sparse fixed fixtures below have a separate physical preflight.
// The ordinary boundary fixture remains model-only; no publication token.
#[cfg(test)]
const SPARSE4096_FIXTURES: [WideFixture; 3] = [
    WideFixture {
        fixture: Fixture {
            name: "wide_rehash4096",
            source: include_str!("heap_map_gate_fixtures/wide_rehash4096.rb"),
            k: 2,
            complete_returns: &[2, 1, 2, 1],
        },
        tier: graph::HeapMapTier::Slots4096,
        operations: 16,
    },
    WideFixture {
        fixture: Fixture {
            name: "wide_peer4096",
            source: include_str!("heap_map_gate_fixtures/wide_peer4096.rb"),
            k: 2,
            complete_returns: &[0, 77, 0, 77],
        },
        tier: graph::HeapMapTier::Slots4096,
        operations: 16,
    },
    WideFixture {
        fixture: Fixture {
            name: "wide_ordinary4096",
            source: include_str!("heap_map_gate_fixtures/wide_ordinary4096.rb"),
            k: 1,
            complete_returns: &[2, 0],
        },
        tier: graph::HeapMapTier::Slots4096,
        operations: 16,
    },
];

#[cfg(test)]
fn sparse4096_literal(
    w: WideFixture,
    mask: usize,
    responses: &[ReserveResponse],
) -> (Option<u64>, Option<usize>, u64) {
    let (missing, peak) = match (w.fixture.name, responses) {
        ("wide_rehash4096", []) => (Some(1), 0),
        ("wide_rehash4096", [Denied]) => (Some(14), 0),
        ("wide_rehash4096", [Available]) => (Some(14), 49_152),
        ("wide_rehash4096", [Denied, Denied]) => (None, 0),
        ("wide_rehash4096", [Available, Denied]) => (None, 49_152),
        ("wide_rehash4096", [Denied, Available]) => (None, 98_304),
        ("wide_rehash4096", [Available, Available]) => (None, 147_456),
        ("wide_peer4096", []) => (Some(2), 0),
        ("wide_peer4096", [Denied]) => (Some(3), 0),
        ("wide_peer4096", [Available]) => (Some(3), 98_304),
        ("wide_peer4096", [Denied, Denied]) => (None, 0),
        ("wide_peer4096", [Denied, Available] | [Available, Denied]) => (None, 98_304),
        ("wide_peer4096", [Available, Available]) => (None, 196_608),
        ("wide_ordinary4096", []) => (Some(1), 0),
        ("wide_ordinary4096", [Denied]) => (None, 0),
        ("wide_ordinary4096", [Available]) => (None, 98_304),
        _ => panic!("unlisted sparse fixture schedule"),
    };
    (
        missing.is_none().then(|| w.fixture.complete_returns[mask]),
        missing,
        peak,
    )
}

#[cfg(test)]
fn sparse4096_checked_artifact(
    w: WideFixture,
) -> (
    crate::typed_sequence_kernel::heap_map_fixture::LinkedHeapMap,
    (usize, usize),
) {
    use crate::typed_sequence_kernel::heap_map_fixture::{link_heap_map, link_heap_map_wide};
    use graph::HeapMapTier::Slots4096;
    use rable_semantics::{HeapMapModelRun as Run, model_closed_heap_map_elf_tier_checked};
    let f = w.fixture;
    let verified = proof::verify_with_tier(f.source, Slots4096).unwrap();
    let graph = verified.graph();
    let tier = decoded_tier(Slots4096);
    assert_eq!(graph.source(), f.source);
    assert_eq!(graph.tier(), Slots4096);
    assert_eq!(graph.sites().len(), w.operations);
    assert_eq!(graph.positive_reserve_sites(), f.k);
    assert_eq!(verified.histories().len(), (1usize << (f.k + 1)) - 1);
    assert_eq!(tier.max_sites(), 16);
    assert_eq!(tier.max_positive_reserve_sites(), 2);
    assert_eq!(tier.max_live_maps(), 2);
    assert_eq!(tier.max_mapping_bytes(), 98_304);
    assert_eq!(tier.max_peak_mapping_bytes(), 196_608);
    assert_eq!(tier.max_operation_events(), 131_072);
    assert_eq!(tier.max_total_events(), Some(1_048_576));
    assert!(link_heap_map(&verified).is_err());
    // Public minimum classification now chooses the same sealed graph, but
    // this fixed fixture still uses its explicitly private original.
    let selected = proof::verify_minimum_tier(f.source).unwrap();
    assert_eq!(selected.graph(), graph);
    assert_eq!(selected.histories(), verified.histories());
    drop(selected);

    let artifact = link_heap_map_wide(&verified).unwrap();
    assert_eq!(artifact.source(), graph.source());
    assert_eq!(artifact.tier(), Slots4096);
    assert!(!artifact.is_public_candidate());
    artifact.check().unwrap();
    let retained = artifact.bytes().to_vec();
    let plan = artifact.plan();
    let catalog = plan.clone();
    compare_catalog(graph, plan).unwrap();
    let mut wrong_catalog = plan.clone();
    wrong_catalog.sites.swap(0, 1);
    assert!(compare_catalog(graph, &wrong_catalog).is_err());
    for other in [Slots8, Slots16, Slots64, Slots256] {
        let mismatch = model_closed_heap_map_elf_tier_checked(
            artifact.bytes(),
            FUEL,
            plan,
            &[],
            decoded_tier(other),
        );
        assert!(matches!(mismatch, Err(e) if e.contains("tier marker")));
    }
    let operations: Vec<_> = graph
        .sites()
        .iter()
        .map(|s| reference_operation(s.operation))
        .collect();
    let mut counts = (0, 0);
    let mut normal = 0;
    for (mask, responses) in schedules(f.k) {
        // Derive every canonical response list independently and locate
        // exactly one immutable source proof history; no per-row reproof,
        // relink, artifact mutation, or mutated schedule catalog.
        let mut proved = verified
            .histories()
            .iter()
            .filter(|h| h.responses == responses);
        let h = proved.next().unwrap();
        assert!(proved.next().is_none());
        let expected = reference::evaluate_tier(tier, &operations, &responses).unwrap();
        let returned = compare_pure(graph, h, &expected).unwrap();
        let (literal_return, missing, literal_peak) = sparse4096_literal(w, mask, &responses);
        assert_eq!(returned, literal_return);
        assert_eq!(
            expected.completion,
            missing.map_or(reference::Completion::Finished, |site| {
                reference::Completion::MissingResponse { site }
            })
        );
        assert_eq!(expected.allocations_consumed, responses.len());
        assert_eq!(expected.unused_allocations, 0);
        let row = GateHistory {
            responses,
            expected,
            returned,
        };
        artifact.check().unwrap();
        assert_eq!(artifact.bytes(), retained.as_slice());
        assert_eq!(plan, &catalog);

        // Execute only the independent machine model, with the original
        // fixed one-million instruction budget. No retry on inconclusive.
        let mut actual = observe(graph, artifact.bytes(), plan, &row.responses)
            .unwrap_or_else(|e| panic!("{} {:?}: {e}", f.name, row.responses));
        compare_machine_history(graph, plan, &row, &actual)
            .unwrap_or_else(|e| panic!("{} {:?}: {e}", f.name, row.responses));

        let (ops, actual_tier) = match &actual {
            Run::Complete(o) => (&o.operations, o.tier),
            Run::MissingResponse(o) => (&o.operations, o.tier),
        };
        assert_eq!(actual_tier, tier);
        let (peak, events) = sparse4096_machine_extent(ops).unwrap();
        assert_eq!(peak, literal_peak);
        if row.responses.len() == f.k && row.responses.iter().all(|&r| r == Available) {
            let Run::Complete(o) = &actual else {
                panic!("fixed sparse map normal history did not finish");
            };
            let expected = *f.complete_returns.last().unwrap();
            assert_eq!(o.elf.exit_arg, expected);
            assert_eq!(u64::from(o.elf.exit), expected);
            normal += 1;
            match f.name {
                "wide_rehash4096" => assert_eq!(ops[14].events.len(), 115_794),
                "wide_peer4096" => assert_eq!(peak, 196_608),
                "wide_ordinary4096" => assert_eq!(ops[14].events.len(), 32_992),
                _ => unreachable!(),
            }
        }
        match &actual {
            Run::Complete(o) => {
                counts.0 += 1;
                assert!(o.elf.instructions <= FUEL);
                eprintln!(
                    "{} {:?}: complete instructions={} exact_events={events} peak_bytes={peak}",
                    f.name, row.responses, o.elf.instructions
                );
            }
            Run::MissingResponse(_) => {
                counts.1 += 1;
                eprintln!(
                    "{} {:?}: missing response exact_completed_events={events} peak_bytes={peak}",
                    f.name, row.responses
                );
            }
        }
        // Tamper a single decoded row in place, not a series of large
        // cloned snapshots. The actual row has already been compared in
        // full. Terminate after the final negative, then drop the row.
        if let Run::Complete(o) = &mut actual {
            o.elf.exit_arg ^= 256;
        } else if let Run::MissingResponse(o) = &mut actual {
            o.requested_bytes ^= 1;
        }
        assert!(compare_machine_history(graph, plan, &row, &actual).is_err());
        if let Run::Complete(o) = &mut actual {
            o.elf.exit_arg ^= 256;
            o.operations[0].offset ^= 1;
        } else if let Run::MissingResponse(o) = &mut actual {
            o.requested_bytes ^= 1;
            o.offset ^= 1;
        }
        assert!(compare_machine_history(graph, plan, &row, &actual).is_err());
        if let Run::Complete(o) = &mut actual {
            o.operations[0].offset ^= 1;
        } else if let Run::MissingResponse(o) = &mut actual {
            o.offset ^= 1;
        }
        match &actual {
            Run::Complete(o) => {
                let event_index = o.operations.iter().position(|op| !op.events.is_empty());
                let byte_index = o.operations.iter().position(|op| !op.after.is_empty());
                if let Some(i) = event_index {
                    let Run::Complete(o) = &mut actual else {
                        unreachable!()
                    };
                    let event = o.operations[i].events.pop().unwrap();
                    assert!(compare_machine_history(graph, plan, &row, &actual).is_err());
                    let Run::Complete(o) = &mut actual else {
                        unreachable!()
                    };
                    o.operations[i].events.push(event);
                }
                if let Some(i) = byte_index {
                    let Run::Complete(o) = &mut actual else {
                        unreachable!()
                    };
                    o.operations[i].after[0].bytes[0] ^= 1;
                    assert!(compare_machine_history(graph, plan, &row, &actual).is_err());
                    let Run::Complete(o) = &mut actual else {
                        unreachable!()
                    };
                    o.operations[i].after[0].bytes[0] ^= 1;
                }
                let Run::Complete(o) = &mut actual else {
                    unreachable!()
                };
                o.tier = decoded_tier(Slots256);
            }
            Run::MissingResponse(_) => {
                let Run::MissingResponse(o) = &mut actual else {
                    unreachable!()
                };
                o.tier = decoded_tier(Slots256);
            }
        }
        assert!(compare_machine_history(graph, plan, &row, &actual).is_err());
        artifact.check().unwrap();
        assert_eq!(artifact.bytes(), retained.as_slice());
        assert_eq!(plan, &catalog);
    }
    assert_eq!(counts, (1usize << f.k, (1usize << f.k) - 1));
    assert_eq!(normal, 1);
    assert!(observe(graph, artifact.bytes(), plan, &vec![Available; f.k + 1]).is_err());
    artifact.check().unwrap();
    assert_eq!(artifact.bytes(), retained.as_slice());
    assert_eq!(plan, &catalog);
    (artifact, counts)
}

#[test]
fn private_sparse4096_exact_same_image_proof_reference_and_decoded_histories() {
    let mut totals = (0, 0);
    for w in SPARSE4096_FIXTURES {
        let (_, counts) = sparse4096_checked_artifact(w);
        totals.0 += counts.0;
        totals.1 += counts.1;
    }
    assert_eq!(totals, (10, 7));
}

// Only rehash and peer fixtures have a physical constructor. The ordinary
// boundary fixture remains exclusively in the model-only corpus above.
#[cfg(test)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum FixedSlots4096MapNativeKind {
    Rehash4096,
    Peer4096,
}
#[cfg(test)]
impl FixedSlots4096MapNativeKind {
    fn fixture(self) -> WideFixture {
        SPARSE4096_FIXTURES[match self {
            Self::Rehash4096 => 0,
            Self::Peer4096 => 1,
        }]
    }
    pub(crate) fn normal(self) -> u8 {
        match self {
            Self::Rehash4096 => 1,
            Self::Peer4096 => 77,
        }
    }
}
#[cfg(test)]
pub(crate) struct FixedSlots4096MapPreflight {
    kind: FixedSlots4096MapNativeKind,
    artifact: crate::typed_sequence_kernel::heap_map_fixture::LinkedHeapMap,
}
#[cfg(test)]
impl FixedSlots4096MapPreflight {
    pub(crate) fn kind(&self) -> FixedSlots4096MapNativeKind {
        self.kind
    }
    pub(crate) fn artifact(
        &self,
    ) -> &crate::typed_sequence_kernel::heap_map_fixture::LinkedHeapMap {
        &self.artifact
    }
}
#[cfg(test)]
pub(crate) fn prepare_fixed_slots4096_physical(
    kind: FixedSlots4096MapNativeKind,
) -> Result<FixedSlots4096MapPreflight, String> {
    let w = kind.fixture();
    if w.tier != graph::HeapMapTier::Slots4096
        || w.fixture.k != 2
        || w.operations != 16
        || w.fixture.complete_returns.last().copied() != Some(u64::from(kind.normal()))
    {
        return Err("sparse 4096 map fixed tier/normal literal differs".into());
    }
    // This is the identical serial full/short proof/reference/byte/decoder
    // gate used by the pure regression. A failed assertion terminates before
    // the held original can acquire executable mode. No re-link or retry.
    let (artifact, counts) = sparse4096_checked_artifact(w);
    if counts != (4, 3)
        || artifact.tier() != graph::HeapMapTier::Slots4096
        || artifact.source() != w.fixture.source
        || artifact.is_public_candidate()
    {
        return Err("sparse 4096 map exact private history coverage differs".into());
    }
    artifact.check()?;
    Ok(FixedSlots4096MapPreflight { kind, artifact })
}

#[test]
fn private_sparse4096_public_denial_and_wrong_source_before_link() {
    let target_dir = tempfile::tempdir().unwrap();
    let target = target_dir.path().join("not-published");
    for w in SPARSE4096_FIXTURES {
        let f = w.fixture;
        assert!(proof::verify_with_tier(f.source, Slots256).is_err());
        // Even after public minimum selection, a privately linked image
        // cannot acquire public publication authority.
        let selected = prepare_selected(f.source).unwrap();
        let verified = proof::verify_with_tier(f.source, w.tier).unwrap();
        let private =
            crate::typed_sequence_kernel::heap_map_fixture::link_heap_map_wide(&verified).unwrap();
        assert_eq!(selected.proof().graph(), verified.graph());
        assert!(!private.is_public_candidate());
        assert!(ModelMatched::check(&selected, &private).is_err());
        private.check().unwrap();
        assert!(!target.exists());
    }
}

#[cfg(test)]
#[path = "heap_map_own_model.rs"]
mod own_model;
#[cfg(test)]
pub(crate) use own_model::check_own_fixed_map;

#[cfg(all(test, unix))]
#[path = "heap_wide_own_model.rs"]
mod own_wide_model;
#[cfg(all(test, unix))]
pub(crate) use own_wide_model::{check_own_fixed_wide_map, own_wide_map_catalog};
