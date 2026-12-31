#![cfg(all(
    feature = "own-o0-single-mixed-build",
    target_os = "linux",
    target_arch = "x86_64"
))]
use rable_codegen::{
    OwnO0Error, OwnO0SingleMixedBuildDirectory as Directory, OwnO0SingleMixedBuildError as Error,
    build_experimental_own_single_mixed_model_elf as build,
};
use rable_logic::{VerifiedSequenceModule, verify_sequence_module};
use rable_mir::owned_sequence;
use std::{
    fs,
    os::unix::fs::{MetadataExt, PermissionsExt, symlink},
};
const MIXED: &str = include_str!("../../../examples/closed-typed-sequence/mixed-status.rb");
const POP: &str = include_str!("../../../examples/closed-typed-sequence/pop-status.rb");
const REPLACE: &str = include_str!("../../../examples/closed-typed-sequence/replace-sample.rb");
const ORDINARY: &str = include_str!("../../../examples/closed-typed-sequence/signed-scalar.rb");
const COMPOSED: &str = include_str!("../../../examples/closed-typed-sequence/composed-mixed.rb");
fn proof(source: &str) -> VerifiedSequenceModule {
    verify_sequence_module(
        &owned_sequence::lower_module(&rable_syntax::parse(source).unwrap()).unwrap(),
    )
    .unwrap()
}
fn root() -> (tempfile::TempDir, Directory) {
    let temp = tempfile::tempdir().unwrap();
    fs::set_permissions(temp.path(), fs::Permissions::from_mode(0o700)).unwrap();
    let cap = Directory::open_private(&fs::canonicalize(temp.path()).unwrap()).unwrap();
    (temp, cap)
}

#[test]
fn original_single_mixed_build_exact_executable_output_report_no_launch() {
    let (temp, dir) = root();
    let p = proof(MIXED);
    let q = proof(&MIXED.replace(
        "vec_try_push(&mut codes,93)",
        "vec_try_push(&mut codes,173)",
    ));
    for (checked, leaf) in [(&p, "first"), (&q, "peer")] {
        let report = build(checked, &dir, leaf).unwrap();
        assert_eq!(
            (
                report.modeled_full_histories,
                report.modeled_short_complete,
                report.modeled_short_incomplete,
                report.max_growth_responses,
                report.modeled_normal_status
            ),
            (2, 0, 1, 1, 41)
        );
        assert_eq!(report.witnesses.old_payload_bytes, 2);
        let path = temp.path().join(leaf);
        let meta = fs::symlink_metadata(&path).unwrap();
        let bytes = fs::read(&path).unwrap();
        assert_eq!(&bytes[..4], b"\x7fELF");
        assert_eq!(meta.mode() & 0o7777, 0o500);
        assert_eq!(meta.nlink(), 1);
        assert!(
            matches!(build(checked,&dir,leaf),Err(Error::OutputRejected(e)) if e.contains("already exists"))
        );
        assert_eq!(fs::read(path).unwrap(), bytes);
    }
    assert_ne!(
        fs::read(temp.path().join("first")).unwrap(),
        fs::read(temp.path().join("peer")).unwrap()
    );
    #[cfg(feature = "own-o0-single-typed-sequence-nonexec")]
    {
        use rable_codegen::{
            OwnO0OriginalTypedSequenceRoute as R,
            OwnO0SingleTypedSequenceOutputDirectory as DataDirectory,
            with_experimental_own_original_single_typed_sequence_model_artifact as with_artifact,
        };
        let data_dir =
            DataDirectory::open_private(&fs::canonicalize(temp.path()).unwrap()).unwrap();
        with_artifact(&p, |artifact| {
            artifact
                .capture_nonexecuting(&p, R::SingleMixed, &data_dir, "data")
                .unwrap();
            Ok(())
        })
        .unwrap();
        let path = temp.path().join("data");
        assert_eq!(fs::symlink_metadata(&path).unwrap().mode() & 0o7777, 0o600);
        assert_eq!(
            fs::read(&path).unwrap(),
            fs::read(temp.path().join("first")).unwrap()
        );
        fs::remove_file(path).unwrap();
    }
    assert_eq!(fs::read_dir(temp.path()).unwrap().count(), 2);
}

#[test]
fn original_single_mixed_build_preserves_destination_and_refuses_other_routes_no_launch() {
    let (temp, dir) = root();
    let p = proof(MIXED);
    let input = temp.path().join("input");
    fs::write(&input, b"fixture input").unwrap();
    let input_id = fs::metadata(&input).unwrap().ino();
    fs::hard_link(&input, temp.path().join("alias")).unwrap();
    symlink("missing", temp.path().join("dangling")).unwrap();
    fs::create_dir(temp.path().join("occupied-dir")).unwrap();
    for leaf in [
        "input",
        "alias",
        "dangling",
        "occupied-dir",
        "",
        ".",
        "..",
        "../escape",
        "/absolute",
        "a/b",
        "a\\b",
        "a\0b",
    ] {
        assert!(
            matches!(build(&p, &dir, leaf), Err(Error::OutputRejected(_))),
            "{leaf:?}"
        );
    }
    for src in [ORDINARY, POP, REPLACE, COMPOSED] {
        assert!(matches!(
            build(&proof(src), &dir, "new"),
            Err(Error::BindingRejected(OwnO0Error::RouteRejected(_)))
        ));
    }
    let dynamic = MIXED.replace(
        "match vec_try_replace(&mut codes,0,41)",
        "let i:u64=0;match vec_try_replace(&mut codes,i,41)",
    );
    assert_ne!(dynamic, MIXED);
    assert!(matches!(
        build(&proof(&dynamic), &dir, "new"),
        Err(Error::BindingRejected(OwnO0Error::RouteRejected(_)))
    ));
    assert_eq!(fs::metadata(&input).unwrap().ino(), input_id);
    assert_eq!(fs::read(&input).unwrap(), b"fixture input");
    assert_eq!(
        fs::metadata(temp.path().join("alias")).unwrap().ino(),
        input_id
    );
    assert!(
        fs::symlink_metadata(temp.path().join("dangling"))
            .unwrap()
            .file_type()
            .is_symlink()
    );
    assert!(
        fs::symlink_metadata(temp.path().join("occupied-dir"))
            .unwrap()
            .is_dir()
    );
    assert_eq!(fs::read_dir(temp.path()).unwrap().count(), 4);
}

#[test]
fn original_single_mixed_build_private_root_identity_and_replacement_no_launch() {
    let outer = tempfile::tempdir().unwrap();
    let original = outer.path().join("original");
    let moved = outer.path().join("moved");
    fs::create_dir(&original).unwrap();
    fs::set_permissions(&original, fs::Permissions::from_mode(0o755)).unwrap();
    let named = fs::canonicalize(&original).unwrap();
    assert!(Directory::open_private(&named).is_err());
    assert!(Directory::open_private(std::path::Path::new(".")).is_err());
    fs::set_permissions(&original, fs::Permissions::from_mode(0o700)).unwrap();
    symlink(&original, outer.path().join("alias")).unwrap();
    assert!(Directory::open_private(&outer.path().join("alias")).is_err());
    let dir = Directory::open_private(&named).unwrap();
    fs::rename(&original, &moved).unwrap();
    fs::create_dir(&original).unwrap();
    fs::set_permissions(&original, fs::Permissions::from_mode(0o700)).unwrap();
    assert!(matches!(
        build(&proof(MIXED), &dir, "output"),
        Err(Error::OutputRejected(_))
    ));
    assert_eq!(fs::read_dir(&original).unwrap().count(), 0);
    assert_eq!(fs::read_dir(&moved).unwrap().count(), 0);
}

#[test]
fn original_single_mixed_build_zero_growth_and_dormant_stored_mutation_no_launch() {
    let (temp, dir) = root();
    let dormant=MIXED.replace("result==17 || result==41","result==17 || result==93")
        .replace(" match vec_try_replace(&mut codes,18446744073709551615,17)", " let dormant:bool=false; if dormant { match vec_try_replace(&mut codes,18446744073709551615,17)")
        .replace(" match vec_try_pop(&mut codes)", " } else {} match vec_try_pop(&mut codes)");
    let zero = r#"#[verified] fn main()->u8 effects [Alloc] ensures{result==47}
    { let mut values:Vec<u8>=vec_empty::<u8>();
      match vec_try_pop(&mut values){ Option::<u8>::Some(x)=>{vec_drop(values);return 99;},Option::<u8>::None=>{}, }
      match vec_try_replace(&mut values,0,9){ Option::<u8>::Some(x)=>{vec_drop(values);return 99;},Option::<u8>::None=>{}, }
      vec_drop(values);return 47;
    }"#;
    for (s, leaf, k, counts, status) in [
        (dormant.as_str(), "dormant", 1, (2, 0, 1), 93),
        (zero, "zero", 0, (1, 0, 0), 47),
    ] {
        let report = build(&proof(s), &dir, leaf).unwrap();
        assert_eq!(
            (
                report.modeled_full_histories,
                report.modeled_short_complete,
                report.modeled_short_incomplete
            ),
            counts
        );
        assert_eq!(report.max_growth_responses, k);
        assert_eq!(report.modeled_normal_status, status);
        let metadata = fs::symlink_metadata(temp.path().join(leaf)).unwrap();
        assert_eq!(metadata.mode() & 0o7777, 0o500);
        assert_eq!(metadata.nlink(), 1);
    }
    assert_eq!(fs::read_dir(temp.path()).unwrap().count(), 2);
}
