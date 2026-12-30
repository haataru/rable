#![cfg(all(
    feature = "own-o0-resource-model",
    target_os = "linux",
    target_arch = "x86_64"
))]

use rable_codegen::{
    OwnO0ByteResourceOutcome as Outcome, OwnO0Error, compile_experimental_own_byte_resource_linked,
    validate_experimental_own_byte_resource_model,
};
use rable_logic::{
    VerifiedResourceProgram, prepare_bounded_resource_graph, prepare_closed_resource_plan,
    verify_resource_program,
};
use rable_semantics::{
    ResourceFixtureAllocation as A, ResourceFixturePrimitive as P, ResourceGraphEvent as Event,
};

fn proof(text: &str) -> VerifiedResourceProgram {
    let source =
        rable_mir::resource_program::lower_source(&rable_syntax::parse(text).unwrap()).unwrap();
    verify_resource_program(&source).unwrap()
}

const GRAPH: &str = r#"
#[verified]
fn relay(v:Vec<u8>) -> Vec<u8> effects [Alloc]
ensures { proof_same_owner(result,old(v)) }
ensures { proof_len(result)==proof_len(old(v)) && proof_cap(result)==proof_cap(old(v)) }
ensures { forall i:u64 in 0..proof_len(old(v)) { proof_at(result,i)==proof_at(old(v),i) } }
{ let returned:Vec<u8>=v; return returned; }
#[verified]
fn inspect(v:&Vec<u8>)->u8 effects [Alloc]
requires { proof_len(v)>0 }
ensures { result==proof_at(v,0) }
{ let observed:u8=vec_at(v,0);return observed; }
#[verified]
fn main()->u8 effects [Alloc]
ensures { result==17 || result==19 || result==42 }
{
 let mut cargo:Vec<u8>=vec_empty::<u8>();
 let ready:bool=vec_try_reserve(&mut cargo,1);
 if ready {} else {vec_drop(cargo);return 17;}
 let pushed:bool=vec_try_push(&mut cargo,73);
 if pushed {} else {vec_drop(cargo);return 99;}
 let mut returned:Vec<u8>=relay(cargo);
 let grew:bool=vec_try_reserve(&mut returned,2);
 let value:u8=inspect(&returned);
 vec_drop(returned);
 if value==73 {} else {return 99;}
 if grew {return 42;} return 19;
}
"#;

#[test]
fn normal_nonfixture_byte_resource_graph_matches_every_complete_and_short_history() {
    for (text, byte) in [(GRAPH.to_owned(), 73), (GRAPH.replace("73", "79"), 79)] {
        let verified = proof(&text);
        let plan = prepare_closed_resource_plan(verified.execution_plan().unwrap()).unwrap();
        let graph = prepare_bounded_resource_graph(&plan).unwrap();
        assert_eq!(graph.entry_bound().positive_reserve_sites, 2);
        let report = validate_experimental_own_byte_resource_model(&graph).unwrap();
        report.check_binding(&graph).unwrap();
        assert_eq!(report.history_counts(), (4, 3));
        assert_eq!(
            report.checked_statuses(),
            &[17, 19, 42].into_iter().collect()
        );
        assert_eq!(
            report.runtime_correspondence_counts(),
            (8, 131, 16, 18, 520, 8)
        );
        let full = report
            .histories()
            .iter()
            .find(|h| h.schedule() == [A::Available, A::Available])
            .unwrap();
        let Outcome::Returned {
            result,
            consumed,
            events,
            retired,
            accepted_owners,
        } = full.outcome()
        else {
            panic!("expected ordinary full outcome");
        };
        assert_eq!((*result, *consumed), (42, 2));
        assert_eq!(retired.len(), 1);
        assert_eq!(accepted_owners.len(), 1);
        assert!(events.iter().any(
            |e| matches!(e, Event::Primitive {operation:P::Push,argument:Some(v),..} if *v==byte)
        ));
        let denied = report
            .histories()
            .iter()
            .find(|h| h.schedule() == [A::Denied])
            .unwrap();
        assert!(matches!(
            denied.outcome(),
            Outcome::Returned {
                result: 17,
                consumed: 1,
                ..
            }
        ));
        for prefix in [&[][..], &[A::Available][..]] {
            let h = report
                .histories()
                .iter()
                .find(|h| h.schedule() == prefix)
                .unwrap();
            assert!(
                matches!(h.outcome(), Outcome::MissingReserveResponse{consumed,..} if *consumed==prefix.len())
            );
        }
        let detached = prepare_bounded_resource_graph(&plan).unwrap();
        assert!(matches!(
            report.check_binding(&detached),
            Err(OwnO0Error::BindingRejected(_))
        ));
    }
}

#[test]
fn normal_zero_reserve_uses_only_original_one_full_history() {
    let verified = proof(
        "#[verified] fn main()->u8 effects [Alloc] ensures{result==61}{let mut v:Vec<u8>=vec_empty::<u8>();let ok:bool=vec_try_reserve(&mut v,0);if ok {} else {vec_drop(v);return 61;} vec_drop(v);return 61;}",
    );
    let plan = prepare_closed_resource_plan(verified.execution_plan().unwrap()).unwrap();
    let graph = prepare_bounded_resource_graph(&plan).unwrap();
    let report = validate_experimental_own_byte_resource_model(&graph).unwrap();
    assert_eq!(report.history_counts(), (1, 0));
    assert_eq!(report.checked_statuses(), &[61].into_iter().collect());
    assert!(
        matches!(report.histories()[0].outcome(), Outcome::Returned{result:61,consumed:0,events,..} if !events.iter().any(|e| matches!(e, Event::Primitive{operation:P::Grow,..})))
    );
}

#[test]
fn normal_linked_byte_resource_artifacts_bind_same_result_different_exact_image_and_proof() {
    let mut originals = Vec::new();
    let mut histories = Vec::new();
    for text in [GRAPH.to_owned(), GRAPH.replace("73", "79")] {
        let verified = proof(&text);
        let plan = prepare_closed_resource_plan(verified.execution_plan().unwrap()).unwrap();
        let graph = prepare_bounded_resource_graph(&plan).unwrap();
        let artifact = compile_experimental_own_byte_resource_linked(&graph).unwrap();
        artifact.check_binding(&graph).unwrap();
        assert_eq!(&artifact.bytes()[..4], b"\x7fELF");
        let report = validate_experimental_own_byte_resource_model(&graph).unwrap();
        assert_eq!(
            report.checked_statuses(),
            artifact.report().checked_statuses()
        );
        assert_eq!(report.histories(), artifact.report().histories());
        assert_eq!(report.history_counts(), (4, 3));
        assert_eq!(
            report.runtime_correspondence_counts(),
            artifact.report().runtime_correspondence_counts()
        );
        let detached = prepare_bounded_resource_graph(&plan).unwrap();
        assert!(matches!(
            artifact.check_binding(&detached),
            Err(OwnO0Error::BindingRejected(_))
        ));
        originals.push(artifact.bytes().to_vec());
        histories.push(artifact.report().histories().to_vec());
    }
    assert_ne!(originals[0], originals[1]);
    assert_ne!(histories[0], histories[1]);
}

#[test]
fn normal_linked_byte_resource_publication_rechecks_graph_and_never_clobbers() {
    use rable_codegen::{OwnO0PublishError, publish_experimental_own_byte_resource_linked};
    use std::{
        fs,
        os::unix::fs::{MetadataExt, symlink},
    };
    let verified = proof(GRAPH);
    let plan = prepare_closed_resource_plan(verified.execution_plan().unwrap()).unwrap();
    let graph = prepare_bounded_resource_graph(&plan).unwrap();
    let detached = prepare_bounded_resource_graph(&plan).unwrap();
    let artifact = compile_experimental_own_byte_resource_linked(&graph).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("out");
    assert!(matches!(
        publish_experimental_own_byte_resource_linked(&artifact, &detached, &path),
        Err(OwnO0PublishError::BindingRejected(_))
    ));
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);
    publish_experimental_own_byte_resource_linked(&artifact, &graph, &path).unwrap();
    let meta = fs::symlink_metadata(&path).unwrap();
    assert_eq!(fs::read(&path).unwrap(), artifact.bytes());
    assert_eq!(meta.nlink(), 1);
    assert_eq!(meta.mode() & 0o500, 0o500);
    assert_eq!(meta.mode() & 0o7022, 0);
    let missing = dir.path().join("missing");
    let dangling = dir.path().join("dangling");
    symlink(&missing, &dangling).unwrap();
    for target in [&path, &dangling, &missing.join("child")] {
        assert!(matches!(
            publish_experimental_own_byte_resource_linked(&artifact, &graph, target),
            Err(OwnO0PublishError::OutputRejected(_))
        ));
    }
    let after = fs::symlink_metadata(&path).unwrap();
    assert_eq!(
        (after.dev(), after.ino(), after.mode()),
        (meta.dev(), meta.ino(), meta.mode())
    );
    assert_eq!(fs::read(&path).unwrap(), artifact.bytes());
    assert_eq!(fs::read_link(&dangling).unwrap(), missing);
    assert!(!missing.exists());
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 2);
}

#[test]
fn normal_resource_profile_matches_full_history_report_mode_and_readback_without_launch() {
    use rable_codegen::build_own_resource_profile;
    use std::{fs, os::unix::fs::PermissionsExt};
    let root = tempfile::tempdir().unwrap();
    let sources=[GRAPH.to_owned(),"#[verified] fn main()->u8 effects [Alloc] ensures{result==61}{let mut v:Vec<u8>=vec_empty::<u8>();let ok:bool=vec_try_reserve(&mut v,0);if ok {} else {vec_drop(v);return 61;} vec_drop(v);return 61;}".to_owned()];
    for (i, text) in sources.iter().enumerate() {
        let verified = proof(text);
        let plan = prepare_closed_resource_plan(verified.execution_plan().unwrap()).unwrap();
        let graph = prepare_bounded_resource_graph(&plan).unwrap();
        let artifact = compile_experimental_own_byte_resource_linked(&graph).unwrap();
        let out = root.path().join(format!("own-{i}"));
        let report = build_own_resource_profile(&verified, &out).unwrap();
        let width = graph.entry_bound().positive_reserve_sites;
        let full: Vec<_> = artifact
            .report()
            .histories()
            .iter()
            .filter(|h| h.schedule().len() == width)
            .collect();
        assert_eq!(report.max_positive_reserve_sites, width);
        assert_eq!(report.modeled_histories, 1usize << width);
        assert_eq!(
            report.modeled_exit_codes,
            artifact
                .report()
                .checked_statuses()
                .iter()
                .copied()
                .collect::<Vec<_>>()
        );
        let mut totals = [0; 4];
        for h in full {
            let Outcome::Returned {
                result,
                consumed,
                events,
                retired,
                accepted_owners,
            } = h.outcome()
            else {
                panic!("full history is not returning")
            };
            for (slot, value) in totals.iter_mut().zip([
                events.len(),
                *consumed,
                retired.len(),
                accepted_owners.len(),
            ]) {
                *slot += value;
            }
            if h.schedule().iter().all(|a| *a == A::Available) {
                assert_eq!(report.modeled_all_available_exit, *result);
            }
        }
        assert_eq!(
            totals,
            [
                report.modeled_events,
                report.modeled_allocation_responses,
                report.modeled_retired_owners,
                report.modeled_return_acceptances
            ]
        );
        let bytes = fs::read(&out).unwrap();
        assert_eq!(bytes, artifact.bytes());
        assert_eq!(
            fs::metadata(&out).unwrap().permissions().mode() & 0o7777,
            0o500
        );
        assert!(build_own_resource_profile(&verified, &out).is_err());
        assert_eq!(fs::read(&out).unwrap(), bytes);
        #[cfg(feature = "legacy-cranelift")]
        {
            let legacy = root.path().join(format!("legacy-{i}"));
            assert_eq!(
                rable_codegen::build_closed_resource_elf(&verified, &legacy).unwrap(),
                report
            );
            assert_eq!(
                fs::metadata(legacy).unwrap().permissions().mode() & 0o7777,
                0o500
            );
        }
    }
}
