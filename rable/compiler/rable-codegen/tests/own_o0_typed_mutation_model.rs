#![cfg(all(
    feature = "own-o0-typed-mutation-model",
    target_os = "linux",
    target_arch = "x86_64"
))]

// Normal dependency, no fixture-whitelist or cfg(test) emitter admission.
use rable_codegen::{
    OwnO0EffectObjectRoute, OwnO0Error, OwnO0TypedMutationOutcome,
    compile_experimental_own_typed_mutation_linked, validate_experimental_own_typed_mutation_model,
};
use rable_logic::{
    VerifiedSequenceModule, prepare_composed_mutation_graph,
    prepare_composed_mutation_machine_layout, verify_sequence_module,
};
use rable_mir::owned_sequence;
use rable_semantics::{
    ComposedMutationObservation, ResourceFixtureAllocation as A, TypedMutationMarkerOutcome as O,
    TypedMutationPrimitive as P,
};
use std::collections::BTreeSet;

const SOURCE: &str = include_str!("../../../examples/closed-typed-sequence/composed-mixed.rb");

fn proof(source: &str) -> VerifiedSequenceModule {
    let source = owned_sequence::lower_module(&rable_syntax::parse(source).unwrap()).unwrap();
    verify_sequence_module(&source).unwrap()
}

fn returned<'a>(
    report: &'a rable_codegen::OwnO0TypedMutationModelReport<'_>,
    schedule: &[A],
) -> &'a ComposedMutationObservation {
    let h = report
        .histories()
        .iter()
        .find(|h| h.schedule() == schedule)
        .unwrap();
    let OwnO0TypedMutationOutcome::Returned(actual) = h.outcome() else {
        panic!("missing completed mutation history");
    };
    actual
}

#[test]
fn normal_library_models_nonfixture_typed_mutation_nominal_peer_and_full_histories() {
    use OwnO0EffectObjectRoute::{TypedMutation, TypedVector};
    let source = SOURCE
        .replace("41", "49")
        .replace("32767", "1234")
        .replace("-32768", "-1234")
        .replace("Peer", "Twin")
        .replace(
            "struct Twin { valid:bool, reading:i16, code:u8 }",
            "struct Twin { valid:bool, reading:i16, code:u8, flag:u8 }",
        )
        .replace(
            "new Twin{valid:true,reading:-1234,code:42}",
            "new Twin{valid:true,reading:-1234,code:73,flag:7}",
        );
    let verified = proof(&source);
    let graph = prepare_composed_mutation_graph(&verified).unwrap();
    let plan = prepare_composed_mutation_machine_layout(&graph).unwrap();
    assert!(matches!(
        validate_experimental_own_typed_mutation_model(&plan, TypedVector),
        Err(OwnO0Error::RouteRejected(_))
    ));
    let report = validate_experimental_own_typed_mutation_model(&plan, TypedMutation).unwrap();
    assert_eq!(report.route(), TypedMutation);
    assert_eq!(report.history_counts(), (8, 7));
    assert_eq!(
        report.runtime_correspondence_counts(),
        (9, 147, 16, 22, 520, 9)
    );
    assert_eq!(report.histories().len(), 15);
    assert_eq!(report.checked_statuses(), &BTreeSet::from([17, 19, 49]));
    report.check_binding(&plan, TypedMutation).unwrap();
    let detached = prepare_composed_mutation_machine_layout(&graph).unwrap();
    assert!(matches!(
        report.check_binding(&detached, TypedMutation),
        Err(OwnO0Error::BindingRejected(_))
    ));
    assert!(matches!(
        report.check_binding(&plan, TypedVector),
        Err(OwnO0Error::BindingRejected(_))
    ));
    assert!(report.histories().iter().any(|h| h.schedule().is_empty()
        && matches!(
            h.outcome(),
            OwnO0TypedMutationOutcome::Incomplete { consumed: 0, .. }
        )));

    for schedule in [[A::Available; 3], [A::Available, A::Available, A::Denied]] {
        let actual = returned(&report, &schedule);
        assert_eq!(actual.ordinary.elf.exit_arg, 49);
        let [none, replace, pop] = actual.mutations.as_slice() else {
            panic!("expected None/Replace/Pop chronology");
        };
        assert_eq!(none.site.outcome, O::None);
        assert_eq!(replace.site.outcome, O::Some);
        assert_eq!(pop.site.outcome, O::Some);
        let owner = none.primitives[0].owner_id;
        let peer = none.owners.iter().find(|o| o.id != owner).unwrap();
        let selected = none.owners.iter().find(|o| o.id == owner).unwrap();
        assert_ne!(peer.shape, selected.shape);
        assert_eq!((selected.stride, peer.stride), (4, 5));
        for (boundary, stored, old) in [
            (none, &[1, 46, 251, 173][..], None),
            (replace, &[0, 210, 4, 49][..], Some([1u8, 46, 251, 173])),
            (pop, &[][..], Some([0u8, 210, 4, 49])),
        ] {
            let state = boundary.live.iter().find(|h| h.id == owner).unwrap();
            let peer_state = boundary.live.iter().find(|h| h.id == peer.id).unwrap();
            assert_eq!(state.bytes, stored);
            assert_eq!(peer_state.bytes, [1, 46, 251, 73, 7]);
            let reads = boundary
                .primitives
                .iter()
                .filter(|p| p.site.primitive == P::Read)
                .map(|p| p.result)
                .collect::<Vec<_>>();
            let fresh = boundary
                .copies
                .iter()
                .filter(|c| {
                    c.activation == boundary.activation && c.copy.freshly_written.iter().any(|b| *b)
                })
                .collect::<Vec<_>>();
            match old {
                Some(old) => {
                    assert_eq!(reads, old.map(i64::from));
                    assert_eq!(fresh.len(), 1);
                    assert_eq!(fresh[0].copy.bytes, old);
                }
                None => {
                    assert!(reads.is_empty());
                    assert!(fresh.is_empty());
                }
            }
        }
    }
    assert!(
        returned(&report, &[A::Denied, A::Available, A::Available])
            .mutations
            .is_empty()
    );
}

#[test]
fn normal_library_models_nonfixture_mutation_adjacent_element_and_precise_tail_extent() {
    use OwnO0EffectObjectRoute::TypedMutation;
    // The existing admitted two-element graph, with changed neighbor,
    // old/replacement values and final result. No fixed source equality.
    let source = SOURCE.replace("proof_cap(result)==2", "proof_cap(result)==3")
        .replace("proof_prefix(result)==[new Sample{valid:false,reading:32767,code:41}]", "proof_prefix(result)==[new Sample{valid:true,reading:-9,code:7},new Sample{valid:false,reading:32767,code:41}]")
        .replace("vec_try_reserve(&mut buffer,2)", "vec_try_reserve(&mut buffer,3)")
        .replace("vec_try_replace(&mut buffer,0,next)", "vec_try_replace(&mut buffer,1,next)")
        .replace("vec_try_reserve(&mut samples,1)", "vec_try_reserve(&mut samples,2)")
        .replace("let item:Sample=new Sample{valid:true,reading:-32768,code:173};", "let neighbor:Sample=new Sample{valid:true,reading:-9,code:7};let first:bool=vec_try_push(&mut samples,neighbor);if first {} else {vec_drop(peers);vec_drop(samples);return 99;}let item:Sample=new Sample{valid:true,reading:-32768,code:173};")
        .replace("reading:-9,code:7", "reading:-10,code:9")
        .replace("41", "57")
        .replace("32767", "32766")
        .replace("-32768", "-123");
    let verified = proof(&source);
    let graph = prepare_composed_mutation_graph(&verified).unwrap();
    let plan = prepare_composed_mutation_machine_layout(&graph).unwrap();
    let report = validate_experimental_own_typed_mutation_model(&plan, TypedMutation).unwrap();
    assert_eq!(report.history_counts(), (8, 7));
    assert_eq!(
        report.runtime_correspondence_counts(),
        (9, 147, 16, 22, 520, 9)
    );
    assert_eq!(report.checked_statuses(), &BTreeSet::from([17, 19, 57]));
    report.check_binding(&plan, TypedMutation).unwrap();
    let linked = compile_experimental_own_typed_mutation_linked(&plan, TypedMutation).unwrap();
    assert_eq!(linked.report().histories(), report.histories());
    assert_eq!(
        linked.report().checked_statuses(),
        report.checked_statuses()
    );
    assert_eq!(
        linked.report().runtime_correspondence_counts(),
        report.runtime_correspondence_counts()
    );
    linked.check_binding(&plan, TypedMutation).unwrap();
    for schedule in [[A::Available; 3], [A::Available, A::Available, A::Denied]] {
        let actual = returned(&report, &schedule);
        assert_eq!(actual.ordinary.elf.exit_arg, 57);
        let [none, replace, pop] = actual.mutations.as_slice() else {
            panic!("expected three original mutation boundaries");
        };
        let owner = none.primitives[0].owner_id;
        let peer = none.owners.iter().find(|o| o.id != owner).unwrap();
        let neighbor: [u8; 4] = [1, 246, 255, 9];
        let old: [u8; 4] = [1, 133, 255, 173];
        let new: [u8; 4] = [0, 254, 127, 57];
        for (boundary, expected) in [
            (none, [neighbor, old].concat()),
            (replace, [neighbor, new].concat()),
            (pop, neighbor.to_vec()),
        ] {
            assert_eq!(
                boundary.live.iter().find(|h| h.id == owner).unwrap().bytes,
                expected
            );
            assert_eq!(
                boundary
                    .live
                    .iter()
                    .find(|h| h.id == peer.id)
                    .unwrap()
                    .bytes,
                [1, 133, 255, 42]
            );
        }
        let writes = replace
            .primitives
            .iter()
            .filter(|p| p.site.primitive == P::Write)
            .map(|p| (p.argument, p.second_argument))
            .collect::<Vec<_>>();
        assert_eq!(
            writes,
            new.iter()
                .enumerate()
                .map(|(i, b)| (Some(4 + i as u64), Some(u64::from(*b))))
                .collect::<Vec<_>>()
        );
        let truncates = pop
            .primitives
            .iter()
            .filter(|p| p.site.primitive == P::TruncateTail)
            .collect::<Vec<_>>();
        assert_eq!(truncates.len(), 1);
        assert_eq!(
            (
                truncates[0].argument,
                truncates[0].second_argument,
                truncates[0].result
            ),
            (Some(8), Some(4), 0)
        );
    }
}

#[test]
fn normal_library_linked_mutation_artifacts_bind_same_result_different_exact_image_and_proof() {
    use OwnO0EffectObjectRoute::{TypedMutation, TypedVector};
    let first = proof(&SOURCE.replace("41", "49").replace("-32768", "-1234"));
    let second = proof(&SOURCE.replace("41", "49").replace("-32768", "-1235"));
    let graph_a = prepare_composed_mutation_graph(&first).unwrap();
    let graph_b = prepare_composed_mutation_graph(&second).unwrap();
    let plan_a = prepare_composed_mutation_machine_layout(&graph_a).unwrap();
    let plan_b = prepare_composed_mutation_machine_layout(&graph_b).unwrap();
    let detached = prepare_composed_mutation_machine_layout(&graph_a).unwrap();
    let a = compile_experimental_own_typed_mutation_linked(&plan_a, TypedMutation).unwrap();
    let b = compile_experimental_own_typed_mutation_linked(&plan_b, TypedMutation).unwrap();
    assert_eq!(a.route(), TypedMutation);
    assert_eq!(&a.bytes()[..4], b"\x7fELF");
    assert_eq!(&b.bytes()[..4], b"\x7fELF");
    assert_ne!(a.bytes(), b.bytes());
    assert_eq!(a.report().checked_statuses(), &BTreeSet::from([17, 19, 49]));
    assert_eq!(a.report().checked_statuses(), b.report().checked_statuses());
    assert_eq!(a.report().history_counts(), (8, 7));
    assert_eq!(a.report().history_counts(), b.report().history_counts());
    assert_ne!(a.report().histories(), b.report().histories());
    assert_eq!(
        a.report().runtime_correspondence_counts(),
        (9, 147, 16, 22, 520, 9)
    );
    assert_eq!(
        a.report().runtime_correspondence_counts(),
        b.report().runtime_correspondence_counts()
    );
    a.check_binding(&plan_a, TypedMutation).unwrap();
    b.check_binding(&plan_b, TypedMutation).unwrap();
    assert!(matches!(
        a.check_binding(&plan_b, TypedMutation),
        Err(OwnO0Error::BindingRejected(_))
    ));
    assert!(matches!(
        a.check_binding(&detached, TypedMutation),
        Err(OwnO0Error::BindingRejected(_))
    ));
    assert!(matches!(
        a.check_binding(&plan_a, TypedVector),
        Err(OwnO0Error::BindingRejected(_))
    ));
    assert!(matches!(
        compile_experimental_own_typed_mutation_linked(&plan_a, TypedVector),
        Err(OwnO0Error::RouteRejected(_))
    ));
}

#[test]
fn normal_library_own_mutation_publication_binds_exact_graph_route_and_preserves_no_clobber() {
    use OwnO0EffectObjectRoute::{TypedMutation, TypedVector};
    use rable_codegen::{OwnO0PublishError, publish_experimental_own_typed_mutation_linked};
    use std::{
        fs,
        os::unix::fs::{MetadataExt, symlink},
    };
    let source = proof(&SOURCE.replace("41", "49").replace("-32768", "-1234"));
    let graph = prepare_composed_mutation_graph(&source).unwrap();
    let plan = prepare_composed_mutation_machine_layout(&graph).unwrap();
    let detached = prepare_composed_mutation_machine_layout(&graph).unwrap();
    let artifact = compile_experimental_own_typed_mutation_linked(&plan, TypedMutation).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let output = dir.path().join("out");
    for (proof, route) in [(&detached, TypedMutation), (&plan, TypedVector)] {
        assert!(matches!(
            publish_experimental_own_typed_mutation_linked(&artifact, proof, route, &output),
            Err(OwnO0PublishError::BindingRejected(_))
        ));
    }
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);
    let existing = dir.path().join("existing");
    fs::write(&existing, b"keep this").unwrap();
    let meta = fs::symlink_metadata(&existing).unwrap();
    let missing = dir.path().join("missing");
    let dangling = dir.path().join("dangling");
    symlink(&missing, &dangling).unwrap();
    for path in [&existing, &dangling, &missing.join("child")] {
        assert!(matches!(
            publish_experimental_own_typed_mutation_linked(&artifact, &plan, TypedMutation, path),
            Err(OwnO0PublishError::OutputRejected(_))
        ));
    }
    assert_eq!(fs::read(&existing).unwrap(), b"keep this");
    let now = fs::symlink_metadata(&existing).unwrap();
    assert_eq!(
        (now.dev(), now.ino(), now.mode()),
        (meta.dev(), meta.ino(), meta.mode())
    );
    assert_eq!(fs::read_link(&dangling).unwrap(), missing);
    assert!(!missing.exists());
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 2);
    publish_experimental_own_typed_mutation_linked(&artifact, &plan, TypedMutation, &output)
        .unwrap();
    assert_eq!(fs::read(&output).unwrap(), artifact.bytes());
    let meta = fs::symlink_metadata(&output).unwrap();
    assert!(meta.is_file());
    assert_eq!(meta.nlink(), 1);
    assert_eq!(meta.mode() & 0o500, 0o500);
    assert_eq!(meta.mode() & 0o7022, 0);
    assert!(matches!(
        publish_experimental_own_typed_mutation_linked(&artifact, &plan, TypedMutation, &output),
        Err(OwnO0PublishError::OutputRejected(_))
    ));
    assert_eq!(fs::read(&output).unwrap(), artifact.bytes());
    assert_eq!(fs::symlink_metadata(&output).unwrap().ino(), meta.ino());
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 3);
}
