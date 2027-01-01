#![cfg(all(
    feature = "own-o0-prefix-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
use rable_codegen::{
    OwnO0Error, compile_experimental_own_file_prefix_linked,
    verify_experimental_own_file_prefix_model,
};
use rable_logic::file_prefix_composite::{
    VerifiedFilePrefixComposite, verify_file_prefix_composite,
};
use rable_mir::file_prefix_composite::check_file_prefix_composite_source;

const DRIVER: &str =
    include_str!("../../rable-mir/tests/fixtures/file-prefix/acquire-prefix-draft.rb.txt");
const ENTRY: &str =
    include_str!("../../rable-mir/tests/fixtures/file-prefix/composite-entry-draft.rb.txt");

fn prove(helper: &str) -> VerifiedFilePrefixComposite {
    let normalized = ENTRY.replace("\r\n", "\n");
    let (_, main) = normalized.split_once("#[verified]\nfn main()").unwrap();
    let source = format!("{DRIVER}\n{helper}\n#[verified]\nfn main(){main}");
    let ast = rable_syntax::parse(&source).unwrap();
    verify_file_prefix_composite(&check_file_prefix_composite_source(&ast).unwrap()).unwrap()
}

const HELPER: &str = r#"
#[verified] #[total]
fn analyze(lo:u64, hi:u64, used:u64) -> u8
    requires { used <= 16 }
    ensures { result <= 7 }
{
    if used == 0 { return 0; }
    if lo % 256 == 65 { return 7; }
    if hi % 256 == 90 { return 6; }
    return 3;
}
"#;

fn exact_prefix_runtime(facts: &rable_codegen::OwnO0FilePrefixRuntimeCorrespondence) {
    assert_eq!(
        (
            facts.runtime_functions,
            facts.relative_text,
            facts.absolute_text,
            facts.signed_absolute_text
        ),
        (12, 230, 67, 29)
    );
    assert_eq!(
        (
            facts.state_bytes,
            facts.files_bytes,
            facts.original_string_bytes,
            facts.linked_string_bytes,
            facts.original_unwind_references
        ),
        (520, 392, 15, 14, 12)
    );
    assert_eq!(
        (
            facts.table_bytes,
            facts.linked_rodata_bytes,
            facts.alignment_padding_bytes,
            facts.companion_functions,
            facts.companion_relocations
        ),
        (63, 79, 2, 3, 2)
    );
    assert!(facts.caller_relocations > 0);
}

#[test]
fn normal_library_models_nonfixture_proof_and_input_without_publication() {
    let proof = prove(HELPER);
    let detached = prove(HELPER);
    let report = verify_experimental_own_file_prefix_model(&proof, Some(b"AB")).unwrap();
    exact_prefix_runtime(report.runtime_correspondence());
    assert_eq!(report.input_exit(), 7);
    assert_eq!(report.input_partitions(), 2);
    assert_eq!(report.negative_cases(), 7);
    assert_eq!(report.covered_terminals(), 16);
    assert_eq!(
        report.complete_cases(),
        report.application_cases() + report.transport_cases()
    );
    assert!(report.decoded_instructions() > 0);
    assert!(report.observed_statuses().contains(&7));
    assert!(report.check_binding(&proof).is_ok());
    assert!(report.check_binding(&detached).is_err());
    assert!(verify_experimental_own_file_prefix_model(&proof, Some(&[0; 18])).is_err());
}

#[test]
fn normal_library_rejects_proved_but_unsupported_conditional_shape() {
    // The logical verifier can prove this unsigned tautology, but the
    // own conditional emitter intentionally supports only literal true or
    // the precise immutable used <= bound predicate.
    let helper = HELPER.replace(
        "requires { used <= 16 }",
        "requires { used <= 16 }\n    requires { lo <= 18446744073709551615 }",
    );
    let proof = prove(&helper);
    let error = verify_experimental_own_file_prefix_model(&proof, Some(b"AB")).unwrap_err();
    assert!(
        error.contains("source precondition outside first conditional file scalar subset"),
        "{error}"
    );
}

#[test]
fn normal_library_retains_distinct_own_images_for_same_result_and_rejects_detachment() {
    // The alternate helper differs on its high-lane branch, not the
    // supplied AB input. Matching observable status alone may not
    // substitute another source or its linked bytes.
    let a = prove(HELPER);
    let b = prove(&HELPER.replace("return 6;", "return 5;"));
    let first = compile_experimental_own_file_prefix_linked(&a, Some(b"AB")).unwrap();
    let second = compile_experimental_own_file_prefix_linked(&b, Some(b"AB")).unwrap();
    for artifact in [&first, &second] {
        exact_prefix_runtime(artifact.report().runtime_correspondence());
        assert_eq!(artifact.report().input_exit(), 7);
        assert_eq!(artifact.report().input_partitions(), 2);
        assert_eq!(artifact.report().negative_cases(), 7);
        assert_eq!(artifact.report().covered_terminals(), 16);
        assert!(artifact.bytes().starts_with(b"\x7fELF"));
    }
    assert_ne!(first.bytes(), second.bytes());
    assert!(first.check_binding(&a).is_ok());
    assert!(second.check_binding(&b).is_ok());
    assert!(matches!(
        first.check_binding(&b),
        Err(OwnO0Error::BindingRejected(_))
    ));
    assert!(matches!(
        compile_experimental_own_file_prefix_linked(&a, Some(&[0; 18])),
        Err(OwnO0Error::RouteRejected(_))
    ));
    // A modeled transport status is still a valid finite artifact result.
    let missing = compile_experimental_own_file_prefix_linked(&a, None).unwrap();
    exact_prefix_runtime(missing.report().runtime_correspondence());
    assert_eq!(missing.report().input_exit(), 131);
    assert!(missing.check_binding(&a).is_ok());
}

#[cfg(feature = "own-o0-prefix-nonexec-publication")]
#[test]
fn normal_library_original_prefix_data_publication_binds_original_no_clobber_no_launch() {
    use std::{fs, os::unix::fs::PermissionsExt};
    let proof = prove(HELPER);
    let detached = prove(HELPER);
    let other = prove(&HELPER.replace("return 3;", "return 4;"));
    let artifact = compile_experimental_own_file_prefix_linked(&proof, Some(b"AB")).unwrap();
    let other_artifact = compile_experimental_own_file_prefix_linked(&other, Some(b"AB")).unwrap();
    assert_eq!(
        artifact.report().input_exit(),
        other_artifact.report().input_exit()
    );
    assert_ne!(artifact.bytes(), other_artifact.bytes());
    let tmp = tempfile::tempdir().unwrap();
    fs::set_permissions(tmp.path(), fs::Permissions::from_mode(0o700)).unwrap();
    let root = rable_codegen::OwnO0ByteOutputDirectory::open_private(tmp.path()).unwrap();
    assert!(artifact.publish_data(&detached, &root, "detached").is_err());
    assert!(artifact.publish_data(&other, &root, "wrong").is_err());
    assert!(
        other_artifact
            .publish_data(&proof, &root, "other-wrong")
            .is_err()
    );
    assert!(artifact.publish_data(&proof, &root, "../escape").is_err());
    assert_eq!(fs::read_dir(tmp.path()).unwrap().count(), 0);
    artifact.publish_data(&proof, &root, "original").unwrap();
    let path = tmp.path().join("original");
    assert_eq!(fs::read(&path).unwrap().as_slice(), artifact.bytes());
    assert_eq!(
        fs::metadata(&path).unwrap().permissions().mode() & 0o7777,
        0o600
    );
    let identity = fs::metadata(&path).unwrap();
    use std::os::unix::fs::MetadataExt;
    assert!(
        other_artifact
            .publish_data(&other, &root, "original")
            .is_err()
    );
    assert_eq!(fs::metadata(&path).unwrap().ino(), identity.ino());
    assert_eq!(fs::read(&path).unwrap().as_slice(), artifact.bytes());
    assert_eq!(fs::read_dir(tmp.path()).unwrap().count(), 1);
    other_artifact.publish_data(&other, &root, "other").unwrap();
    assert_eq!(
        fs::read(tmp.path().join("other")).unwrap().as_slice(),
        other_artifact.bytes()
    );
    assert_eq!(fs::read_dir(tmp.path()).unwrap().count(), 2);
}
