//! Real completed bulk model -> data-only held output. No image is launched.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use rable_codegen::{
    OwnBulkStreamOutputDirectory, model_experimental_own_bulk_stream_linked as model,
};
use rable_logic::{VerifiedBulkStreamLoop, verify_bounded_bulk_stream};
use rable_semantics::{bulk_stream_reference::BulkResponse, byte_vec::ReserveOutcome};
use std::{
    fs,
    os::unix::{
        fs::symlink,
        fs::{MetadataExt, PermissionsExt},
    },
};

const SOURCE: &str = include_str!("../../rable-mir/tests/fixtures/byte-buffer/bulk-stream-loop.rb");

fn proof() -> VerifiedBulkStreamLoop {
    let source = rable_syntax::parse(&SOURCE.replace("4096", "3")).unwrap();
    let plan = rable_mir::bulk_stream_loop::lower_source(&source).unwrap();
    verify_bounded_bulk_stream(&plan).unwrap()
}

#[test]
fn exact_bulk_nonexec_replay_and_atomic_read_only_publication() {
    let p = proof();
    let reserve = ReserveOutcome::Available;
    let reads = [BulkResponse::Data(&[254]), BulkResponse::Data(&[0, 7])];
    let model = model(&p, reserve, &reads).unwrap();
    let temp = tempfile::Builder::new()
        .permissions(fs::Permissions::from_mode(0o700))
        .tempdir()
        .unwrap();
    let root = temp.path().canonicalize().unwrap();
    let out = OwnBulkStreamOutputDirectory::open_private(&root).unwrap();

    // Preexisting destination and symlink cannot be clobbered.
    fs::write(root.join("existing"), b"keep original").unwrap();
    symlink("existing", root.join("alias")).unwrap();
    for leaf in ["existing", "alias", "../outside", "a/b", ".", ".."] {
        assert!(
            model
                .publish_nonexecuting(&p, reserve, &reads, &out, leaf)
                .is_err()
        );
    }
    assert_eq!(fs::read(root.join("existing")).unwrap(), b"keep original");

    // Same exact proof object (not independently admitted equal source),
    // exact response partition and reserve policy all matter.
    assert!(
        model
            .publish_nonexecuting(&p.clone(), reserve, &reads, &out, "clone")
            .is_err()
    );
    assert!(
        model
            .publish_nonexecuting(
                &p,
                reserve,
                &[BulkResponse::Data(&[254, 0, 7])],
                &out,
                "partition"
            )
            .is_err()
    );
    assert!(
        model
            .publish_nonexecuting(&p, ReserveOutcome::Denied, &reads, &out, "denied-policy")
            .is_err()
    );
    model
        .publish_nonexecuting(&p, reserve, &reads, &out, "image-data")
        .unwrap();
    let path = root.join("image-data");
    let stored = fs::read(&path).unwrap();
    let meta = fs::symlink_metadata(&path).unwrap();
    assert!(meta.is_file());
    assert_eq!(meta.mode() & 0o7777, 0o400);
    assert_eq!(meta.nlink(), 1);
    model.check_readback(&p, reserve, &reads, &stored).unwrap();
    assert_eq!(stored, model.modeled_complete_image().unwrap());
    assert!(
        model
            .publish_nonexecuting(&p, reserve, &reads, &out, "image-data")
            .is_err()
    );
    assert_eq!(fs::read(path).unwrap(), stored);
    assert_eq!(fs::read_dir(root).unwrap().count(), 3); // no leftover private stage
}

#[test]
fn incomplete_bulk_never_has_capture_authority_and_root_identity_is_held() {
    let p = proof();
    let reads = [BulkResponse::Data(&[1])];
    let reserve = ReserveOutcome::Available;
    let incomplete = model(&p, reserve, &reads).unwrap();
    let complete_reads = [BulkResponse::Eof];
    let complete = model(&p, reserve, &complete_reads).unwrap();
    let temp = tempfile::Builder::new()
        .permissions(fs::Permissions::from_mode(0o700))
        .tempdir()
        .unwrap();
    let parent = temp.path().canonicalize().unwrap();
    let root = parent.join("out");
    fs::create_dir(&root).unwrap();
    fs::set_permissions(&root, fs::Permissions::from_mode(0o700)).unwrap();
    let out = OwnBulkStreamOutputDirectory::open_private(&root).unwrap();
    assert!(
        incomplete
            .publish_nonexecuting(&p, reserve, &reads, &out, "partial")
            .is_err()
    );
    assert!(!root.join("partial").exists());

    // Replacing a named directory cannot redirect the held output
    // capability into its new inode.
    fs::rename(&root, parent.join("displaced")).unwrap();
    fs::create_dir(&root).unwrap();
    fs::set_permissions(&root, fs::Permissions::from_mode(0o700)).unwrap();
    assert!(
        complete
            .publish_nonexecuting(&p, reserve, &complete_reads, &out, "redirected")
            .is_err()
    );
    assert!(!root.join("redirected").exists() && !parent.join("displaced/redirected").exists());
    fs::set_permissions(&root, fs::Permissions::from_mode(0o755)).unwrap();
    assert!(OwnBulkStreamOutputDirectory::open_private(&root).is_err());
}
