#![cfg(all(
    feature = "own-o0-single-typed-sequence-nonexec",
    target_os = "linux",
    target_arch = "x86_64"
))]
use rable_codegen::{
    OwnO0OriginalTypedSequenceRoute as R, OwnO0SingleTypedSequenceCaptureError as E,
    OwnO0SingleTypedSequenceOutputDirectory as Dir,
    with_experimental_own_original_single_typed_sequence_model_artifact as with_artifact,
};
use rable_logic::{VerifiedSequenceModule, verify_sequence_module};
use rable_mir::owned_sequence;
use std::{
    fs,
    os::unix::fs::{MetadataExt, PermissionsExt, symlink},
};

const SIGNED: &str = include_str!("../../../examples/closed-typed-sequence/signed-scalar.rb");
const POP: &str = include_str!("../../../examples/closed-typed-sequence/pop-status.rb");
const REPLACE: &str = include_str!("../../../examples/closed-typed-sequence/replace-sample.rb");
const MIXED: &str = include_str!("../../../examples/closed-typed-sequence/mixed-status.rb");
fn proof(s: &str) -> VerifiedSequenceModule {
    let source = owned_sequence::lower_module(&rable_syntax::parse(s).unwrap()).unwrap();
    verify_sequence_module(&source).unwrap()
}

#[test]
fn normal_nonexec_capture_all_original_single_routes_private_leaf_no_launch() {
    let changed = MIXED.replace(
        "vec_try_push(&mut codes,93)",
        "vec_try_push(&mut codes,173)",
    );
    let mut mixed_bytes = Vec::new();
    for (s, route, status) in [
        (SIGNED, R::SingleOrdinary, 73),
        (POP, R::SinglePop, 93),
        (REPLACE, R::SingleReplace, 137),
        (MIXED, R::SingleMixed, 41),
        (&changed, R::SingleMixed, 41),
    ] {
        let p = proof(s);
        let detached = proof(s);
        let fixture = tempfile::tempdir().unwrap();
        let path = fixture.path().canonicalize().unwrap();
        fs::set_permissions(&path, fs::Permissions::from_mode(0o700)).unwrap();
        let input = path.join("input.rb");
        fs::write(&input, s.as_bytes()).unwrap();
        let input_id = fs::symlink_metadata(&input).unwrap();
        fs::hard_link(&input, path.join("input-alias")).unwrap();
        fs::create_dir(path.join("directory")).unwrap();
        symlink("missing", path.join("symlink")).unwrap();
        let root = Dir::open_private(&path).unwrap();
        with_artifact(&p, |artifact| {
            assert_eq!(artifact.report().modeled_normal_status(), status);
            assert!(matches!(
                artifact.capture_nonexecuting(&detached, route, &root, "out"),
                Err(E::BindingRejected(_))
            ));
            for wrong in [
                R::SingleOrdinary,
                R::SinglePop,
                R::SingleReplace,
                R::SingleMixed,
                R::ComposedMixed,
                R::ComposedOrdinary,
            ] {
                if wrong != route {
                    assert!(matches!(
                        artifact.capture_nonexecuting(&p, wrong, &root, "out"),
                        Err(E::BindingRejected(_))
                    ));
                }
            }
            for leaf in [
                "",
                "..",
                ".",
                "/absolute",
                "../outside",
                "a/b",
                "a\\b",
                "nul\0leaf",
                "input.rb",
                "input-alias",
                "directory",
                "symlink",
            ] {
                // All errors must precede any output name.
                assert!(matches!(
                    artifact.capture_nonexecuting(&p, route, &root, leaf),
                    Err(E::OutputRejected(_))
                ));
            }
            assert!(!path.join("out").exists());
            artifact
                .capture_nonexecuting(&p, route, &root, "out")
                .unwrap();
            let installed = fs::symlink_metadata(path.join("out")).unwrap();
            assert!(installed.is_file());
            assert_eq!(installed.mode() & 0o7777, 0o600);
            assert_eq!(installed.nlink(), 1);
            let captured = fs::read(path.join("out")).unwrap();
            assert!(captured.starts_with(b"\x7fELF"));
            assert!(matches!(
                artifact.capture_nonexecuting(&p, route, &root, "out"),
                Err(E::OutputRejected(_))
            ));
            assert_eq!(fs::read(path.join("out")).unwrap(), captured);
            artifact.check_binding(&p, route)?;
            artifact
                .capture_nonexecuting(&p, route, &root, "second")
                .unwrap();
            assert_eq!(fs::read(path.join("second")).unwrap(), captured);
            if route == R::SingleMixed {
                mixed_bytes.push(captured);
            }
            Ok(())
        })
        .unwrap();
        assert_eq!(fs::read(&input).unwrap(), s.as_bytes());
        let after = fs::symlink_metadata(&input).unwrap();
        assert_eq!((after.dev(), after.ino()), (input_id.dev(), input_id.ino()));
        assert_eq!(after.nlink(), 2);
        assert!(
            fs::symlink_metadata(path.join("symlink"))
                .unwrap()
                .is_symlink()
        );
        assert_eq!(fs::read_dir(&path).unwrap().count(), 6);
    }
    assert_eq!(mixed_bytes.len(), 2);
    assert_ne!(mixed_bytes[0], mixed_bytes[1]);
}

#[test]
fn normal_nonexec_output_directory_rejects_noncanonical_nonprivate_and_replaced_root_no_launch() {
    let p = proof(MIXED);
    let outer = tempfile::tempdir().unwrap();
    let outer = outer.path().canonicalize().unwrap();
    let dir = outer.join("private");
    fs::create_dir(&dir).unwrap();
    fs::set_permissions(&dir, fs::Permissions::from_mode(0o755)).unwrap();
    assert!(Dir::open_private(&dir).is_err());
    fs::set_permissions(&dir, fs::Permissions::from_mode(0o700)).unwrap();
    let link = outer.join("alias");
    symlink(&dir, &link).unwrap();
    assert!(Dir::open_private(&link).is_err());
    assert!(Dir::open_private(std::path::Path::new("relative")).is_err());
    assert!(Dir::open_private(&dir.join("missing")).is_err());
    let root = Dir::open_private(&dir).unwrap();
    let swapped = outer.join("swapped");
    fs::rename(&dir, &swapped).unwrap();
    fs::create_dir(&dir).unwrap();
    fs::set_permissions(&dir, fs::Permissions::from_mode(0o700)).unwrap();
    with_artifact(&p, |artifact| {
        assert!(matches!(
            artifact.capture_nonexecuting(&p, R::SingleMixed, &root, "out"),
            Err(E::OutputRejected(_))
        ));
        Ok(())
    })
    .unwrap();
    assert_eq!(fs::read_dir(&dir).unwrap().count(), 0);
    assert_eq!(fs::read_dir(&swapped).unwrap().count(), 0);
}
