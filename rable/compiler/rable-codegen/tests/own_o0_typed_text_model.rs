#![cfg(all(
    feature = "own-o0-typed-text-model",
    target_os = "linux",
    target_arch = "x86_64"
))]

// Normal dependency, no fixture whitelist or test-only emitter.
use rable_codegen::{
    OwnO0Error, OwnO0TypedTextOutcome, OwnO0TypedTextRuntimeCorrespondence,
    compile_experimental_own_typed_text_linked, validate_experimental_own_typed_text_model,
};
use rable_logic::{
    VerifiedSequenceModule, prepare_composed_text_graph, prepare_composed_text_machine_layout,
    verify_sequence_module,
};
use rable_mir::owned_sequence;
use rable_semantics::{ResourceFixtureAllocation as A, TextTypedEvent};
use std::collections::BTreeSet;

fn proof(source: &str) -> VerifiedSequenceModule {
    let source = owned_sequence::lower_module(&rable_syntax::parse(source).unwrap()).unwrap();
    verify_sequence_module(&source).unwrap()
}

fn source(first: u8, second: u8) -> String {
    format!(
        r#"
#[verified] fn transfer(t:String)->String effects [Alloc]
ensures{{proof_same_owner(result,old(t))}}
ensures{{proof_cap(result)==proof_cap(old(t)) && proof_prefix(result)==proof_prefix(old(t))}}
{{let n:u64=string_byte_len(&t);return t;}}
#[verified] fn main()->u8 effects [Alloc]
ensures{{result==12 || result==13 || result==52 || result==53}}
{{
 let mut v:Vec<u8>=vec_empty::<u8>();
 let mut peer:Vec<u16>=vec_empty::<u16>();
 let a:bool=vec_try_reserve(&mut v,3);
 if a{{}}else{{vec_drop(peer);vec_drop(v);return 12;}}
 let b:bool=vec_try_reserve(&mut peer,1);
 if b{{}}else{{vec_drop(peer);vec_drop(v);return 13;}}
 let p:bool=vec_try_push(&mut peer,43981);
 let x:bool=vec_try_push(&mut v,{first});
 let y:bool=vec_try_push(&mut v,{second});
 match string_try_from_utf8(v){{
   Result::<String,Vec<u8>>::Ok(t)=>{{
      let moved:String=transfer(t);
      let selected:u8=string_byte_at(&moved,1);
      let restored:Vec<u8>=string_into_bytes(moved);
      vec_drop(restored);vec_drop(peer);return 52;
   }},
   Result::<String,Vec<u8>>::Err(raw)=>{{vec_drop(raw);vec_drop(peer);return 53;}},
 }}
}}
"#
    )
}

#[test]
fn normal_library_models_distinct_text_proofs_owner_transfer_utf8_and_short_histories() {
    // Same statuses and two genuinely different valid UTF8 inputs.
    for expected in [[195, 169], [194, 161]] {
        let p = proof(&source(expected[0], expected[1]));
        let graph = prepare_composed_text_graph(&p).unwrap();
        let layout = prepare_composed_text_machine_layout(&graph).unwrap();
        let report = validate_experimental_own_typed_text_model(&layout).unwrap();
        report.check_binding(&layout).unwrap();
        let detached = prepare_composed_text_machine_layout(&graph).unwrap();
        assert!(matches!(
            report.check_binding(&detached),
            Err(OwnO0Error::BindingRejected(_))
        ));
        assert_eq!(report.history_counts(), (4, 3));
        assert_eq!(
            report.runtime_correspondence(),
            OwnO0TypedTextRuntimeCorrespondence {
                functions: 9,
                relative_text: 147,
                absolute_text: 16,
                signed_absolute_text: 23,
                state_bytes: 520,
                table_bytes: 63,
                linked_rodata_bytes: 63,
                alignment_padding_bytes: 0,
                original_unwind_references: 9
            }
        );
        assert_eq!(report.checked_statuses(), &BTreeSet::from([12, 13, 52]));
        assert_eq!(report.modeled_normal_status(), 52);
        let full = report
            .histories()
            .iter()
            .find(|h| h.schedule() == [A::Available; 2])
            .unwrap();
        let OwnO0TypedTextOutcome::Returned(actual) = full.outcome() else {
            panic!("no actual complete observation");
        };
        assert_eq!(actual.elf.exit_arg, 52);
        let v = actual
            .events
            .iter()
            .find_map(|e| {
                if let TextTypedEvent::Utf8(v) = e {
                    Some(v)
                } else {
                    None
                }
            })
            .unwrap();
        assert_eq!(v.result, 1);
        assert_eq!(v.before, v.after);
        assert_eq!(
            v.before.iter().find(|h| h.id == v.owner_id).unwrap().bytes,
            expected
        );
        assert!(
            v.before
                .iter()
                .any(|h| h.id != v.owner_id && h.bytes == [0xcd, 0xab])
        );
        let mut missing = 0;
        for h in report.histories() {
            if let OwnO0TypedTextOutcome::Incomplete {
                consumed,
                diagnostic,
                ..
            } = h.outcome()
            {
                assert_eq!(*consumed, h.schedule().len());
                assert!(
                    diagnostic.starts_with(
                        "resource fixture allocation schedule exhausted (inconclusive)"
                    )
                );
                missing += 1;
            }
        }
        assert_eq!(missing, 2);
    }
}

#[test]
fn normal_library_models_refused_utf8_without_altering_owner_and_rejects_false_source_proof() {
    let p = proof(&source(226, 130)); // incomplete three-byte sequence
    let graph = prepare_composed_text_graph(&p).unwrap();
    let layout = prepare_composed_text_machine_layout(&graph).unwrap();
    let report = validate_experimental_own_typed_text_model(&layout).unwrap();
    assert_eq!(report.history_counts(), (4, 3));
    assert_eq!(
        report.runtime_correspondence(),
        OwnO0TypedTextRuntimeCorrespondence {
            functions: 9,
            relative_text: 147,
            absolute_text: 16,
            signed_absolute_text: 23,
            state_bytes: 520,
            table_bytes: 63,
            linked_rodata_bytes: 63,
            alignment_padding_bytes: 0,
            original_unwind_references: 9
        }
    );
    assert_eq!(report.checked_statuses(), &BTreeSet::from([12, 13, 53]));
    assert_eq!(report.modeled_normal_status(), 53);
    let full = report
        .histories()
        .iter()
        .find(|h| h.schedule() == [A::Available; 2])
        .unwrap();
    let OwnO0TypedTextOutcome::Returned(actual) = full.outcome() else {
        panic!("no actual complete observation");
    };
    let v = actual
        .events
        .iter()
        .find_map(|e| {
            if let TextTypedEvent::Utf8(v) = e {
                Some(v)
            } else {
                None
            }
        })
        .unwrap();
    assert_eq!(v.result, 0);
    assert_eq!(v.before, v.after);
    assert_eq!(
        v.before.iter().find(|h| h.id == v.owner_id).unwrap().bytes,
        [226, 130]
    );
    assert!(
        v.before
            .iter()
            .any(|h| h.id != v.owner_id && h.bytes == [0xcd, 0xab])
    );
    let false_source = source(226, 130).replace(
        "result==12 || result==13 || result==52 || result==53",
        "result==52",
    );
    let source =
        owned_sequence::lower_module(&rable_syntax::parse(&false_source).unwrap()).unwrap();
    assert!(verify_sequence_module(&source).is_err());
}

#[test]
fn normal_library_linked_text_artifacts_bind_same_result_distinct_image_and_exact_proof() {
    let a = proof(&source(195, 169));
    let b = proof(&source(194, 161));
    let ga = prepare_composed_text_graph(&a).unwrap();
    let gb = prepare_composed_text_graph(&b).unwrap();
    let pa = prepare_composed_text_machine_layout(&ga).unwrap();
    let pb = prepare_composed_text_machine_layout(&gb).unwrap();
    let first = compile_experimental_own_typed_text_linked(&pa).unwrap();
    let second = compile_experimental_own_typed_text_linked(&pb).unwrap();
    assert_ne!(first.bytes(), second.bytes());
    assert_eq!(&first.bytes()[..4], b"\x7fELF");
    assert_eq!(
        first.report().checked_statuses(),
        second.report().checked_statuses()
    );
    assert_eq!(
        first.report().runtime_correspondence(),
        second.report().runtime_correspondence()
    );
    assert_eq!(first.report().modeled_normal_status(), 52);
    assert_eq!(second.report().modeled_normal_status(), 52);
    assert_ne!(first.report().histories(), second.report().histories());
    for (artifact, plan) in [(&first, &pa), (&second, &pb)] {
        artifact.check_binding(plan).unwrap();
        let same_report = validate_experimental_own_typed_text_model(plan).unwrap();
        assert_eq!(artifact.report().history_counts(), (4, 3));
        assert_eq!(artifact.report().histories(), same_report.histories());
        assert_eq!(
            artifact.report().checked_statuses(),
            same_report.checked_statuses()
        );
        assert_eq!(
            artifact.report().runtime_correspondence(),
            same_report.runtime_correspondence()
        );
        assert_eq!(
            artifact.report().modeled_normal_status(),
            same_report.modeled_normal_status()
        );
    }
    assert!(matches!(
        first.check_binding(&pb),
        Err(OwnO0Error::BindingRejected(_))
    ));
    assert!(matches!(
        second.check_binding(&pa),
        Err(OwnO0Error::BindingRejected(_))
    ));
    let detached = prepare_composed_text_machine_layout(&ga).unwrap();
    assert!(matches!(
        first.check_binding(&detached),
        Err(OwnO0Error::BindingRejected(_))
    ));
}

#[test]
fn normal_library_own_text_publication_rebinds_exact_proof_and_preserves_no_clobber() {
    use rable_codegen::{OwnO0PublishError, publish_experimental_own_typed_text_linked};
    use std::{
        fs,
        os::unix::fs::{MetadataExt, symlink},
    };
    let p = proof(&source(195, 169));
    let graph = prepare_composed_text_graph(&p).unwrap();
    let plan = prepare_composed_text_machine_layout(&graph).unwrap();
    let detached = prepare_composed_text_machine_layout(&graph).unwrap();
    let artifact = compile_experimental_own_typed_text_linked(&plan).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let output = dir.path().join("out");
    let missing = dir.path().join("missing");
    assert!(matches!(
        publish_experimental_own_typed_text_linked(&artifact, &detached, &missing.join("child")),
        Err(OwnO0PublishError::BindingRejected(_))
    ));
    assert!(matches!(
        publish_experimental_own_typed_text_linked(&artifact, &detached, &output),
        Err(OwnO0PublishError::BindingRejected(_))
    ));
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);
    let existing = dir.path().join("existing");
    fs::write(&existing, b"keep").unwrap();
    let previous = fs::symlink_metadata(&existing).unwrap();
    let dangling = dir.path().join("dangling");
    symlink(&missing, &dangling).unwrap();
    for target in [&existing, &dangling, &missing.join("child")] {
        assert!(matches!(
            publish_experimental_own_typed_text_linked(&artifact, &plan, target),
            Err(OwnO0PublishError::OutputRejected(_))
        ));
    }
    let current = fs::symlink_metadata(&existing).unwrap();
    assert_eq!(
        (previous.dev(), previous.ino(), previous.mode()),
        (current.dev(), current.ino(), current.mode())
    );
    assert_eq!(fs::read(&existing).unwrap(), b"keep");
    assert_eq!(fs::read_link(&dangling).unwrap(), missing);
    assert!(!missing.exists());
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 2);
    publish_experimental_own_typed_text_linked(&artifact, &plan, &output).unwrap();
    assert_eq!(fs::read(&output).unwrap(), artifact.bytes());
    let meta = fs::symlink_metadata(&output).unwrap();
    assert_eq!(meta.nlink(), 1);
    assert_eq!(meta.mode() & 0o500, 0o500);
    assert_eq!(meta.mode() & 0o7022, 0);
    assert!(matches!(
        publish_experimental_own_typed_text_linked(&artifact, &plan, &output),
        Err(OwnO0PublishError::OutputRejected(_))
    ));
    assert_eq!(fs::read(&output).unwrap(), artifact.bytes());
    assert_eq!(fs::symlink_metadata(&output).unwrap().ino(), meta.ino());
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 3);
}
