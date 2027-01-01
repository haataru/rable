//! Same-inode model-only publication regression for selected Map8 and
//! sparse legacy 4096. Mutate only compiler-private test output.
use super::*;
use crate::o0::{
    legacy_heap_map_model::publish_selected_legacy_profile,
    typed_heap_map_model::publish_typed_heap_map_profile,
};
use std::os::unix::fs::symlink;
const TYPED: &str = include_str!("../../../tests/fixtures/public_typed_heap_map_payload.rb");
const LEGACY: &str = include_str!("../../../tests/fixtures/public_heap_map_4096.rb");

fn staged(parent: &std::path::Path) -> PathBuf {
    let dir = fs::read_dir(parent)
        .unwrap()
        .map(|e| e.unwrap().path())
        .find(|path| path.is_dir())
        .expect("original private link absent");
    dir.join("private-own-o0-wide-map-model")
}

#[test]
fn original_heap_map_selected_profiles_publish_the_observed_inode_and_no_copy() {
    let root = tempfile::tempdir().unwrap();
    let proof = heap_map_proof::verify_typed(TYPED).unwrap();
    let out = root.path().join("typed");
    let (meta, data) = publish_typed_heap_map_profile(&proof, &out, |_| {
        let path = staged(root.path());
        let meta = fs::symlink_metadata(&path).unwrap();
        assert_eq!(meta.mode() & 0o7777, 0o400);
        assert_eq!(meta.nlink(), 1);
        Ok((meta, fs::read(path).unwrap()))
    })
    .unwrap();
    let verify = |out: &std::path::Path, old: fs::Metadata, data: &[u8]| {
        let new = fs::symlink_metadata(out).unwrap();
        assert_eq!(
            (new.dev(), new.ino(), new.uid()),
            (old.dev(), old.ino(), old.uid())
        );
        assert_eq!(new.mode() & 0o7777, 0o500);
        assert_eq!(new.nlink(), 1);
        assert_eq!(fs::read(out).unwrap(), data);
    };
    verify(&out, meta, &data);
    let out = root.path().join("sparse");
    let classified = crate::heap_map_compare::classify_source(LEGACY).unwrap();
    let (meta, data) = publish_selected_legacy_profile(LEGACY, classified, &out, |report| {
        assert_eq!(
            report.tier(),
            rable_mir::heap_map_graph::HeapMapTier::Slots4096
        );
        let path = staged(root.path());
        Ok((
            fs::symlink_metadata(&path).unwrap(),
            fs::read(path).unwrap(),
        ))
    })
    .unwrap();
    verify(&out, meta, &data);
    assert_eq!(fs::read_dir(root.path()).unwrap().count(), 2);
}

#[test]
fn original_typed_map_held_profile_refuses_image_changes_and_late_occupants_no_launch() {
    let proof = heap_map_proof::verify_typed(TYPED).unwrap();
    for change in 0..5 {
        let root = tempfile::tempdir().unwrap();
        let out = root.path().join("output");
        let result = publish_typed_heap_map_profile(&proof, &out, |_| {
            let path = staged(root.path());
            match change {
                0 => {
                    let bytes = fs::read(&path).unwrap();
                    fs::rename(&path, path.with_file_name("original-held")).unwrap();
                    fs::write(&path, bytes).unwrap();
                    fs::set_permissions(&path, fs::Permissions::from_mode(0o400)).unwrap();
                }
                1 => {
                    fs::set_permissions(&path, fs::Permissions::from_mode(0o600)).unwrap();
                    let file = OpenOptions::new().write(true).open(&path).unwrap();
                    file.write_all_at(b"x", 0).unwrap();
                    file.set_permissions(fs::Permissions::from_mode(0o400))
                        .unwrap();
                }
                2 => {
                    fs::write(&out, b"late occupant").unwrap();
                }
                3 => {
                    symlink("missing", &out).unwrap();
                }
                4 => return Err::<(), _>("resource refusal sentinel".into()),
                _ => unreachable!(),
            }
            Ok(())
        });
        assert!(result.is_err());
        match change {
            2 => assert_eq!(fs::read(&out).unwrap(), b"late occupant"),
            3 => assert_eq!(fs::read_link(&out).unwrap(), PathBuf::from("missing")),
            _ => assert!(!out.exists()),
        }
        assert_eq!(
            fs::read_dir(root.path()).unwrap().count(),
            usize::from(matches!(change, 2 | 3))
        );
    }
}

#[test]
fn original_heap_map_commit_links_held_inode_not_replaced_staging_name_no_clobber() {
    // Exercise only the private final link primitive; no generated ELF launch.
    // The full typed/legacy tests above separately verify the original proof,
    // model replay, mode and staged identity before reaching this primitive.
    let root = tempfile::tempdir().unwrap();
    let path = root.path().join("staging");
    fs::write(&path, b"observed bytes").unwrap();
    let image = File::open(&path).unwrap();
    image
        .set_permissions(fs::Permissions::from_mode(0o500))
        .unwrap();
    let old = image.metadata().unwrap();
    let moved = root.path().join("retained");
    fs::rename(&path, &moved).unwrap();
    fs::write(&path, b"substitute").unwrap();
    let parent = File::open(root.path()).unwrap();
    let output = root.path().join("output");
    install_profile_inode(&image, &parent, &output).unwrap();
    let actual = fs::symlink_metadata(&output).unwrap();
    assert_eq!(
        (actual.dev(), actual.ino(), actual.uid()),
        (old.dev(), old.ino(), old.uid())
    );
    assert_eq!(actual.mode() & 0o7777, 0o500);
    assert_eq!(actual.nlink(), 2);
    assert_eq!(fs::read(&output).unwrap(), b"observed bytes");
    assert_eq!(fs::read(&path).unwrap(), b"substitute");
    assert!(install_profile_inode(&image, &parent, &output).is_err());
    let dangling = root.path().join("dangling");
    symlink("missing", &dangling).unwrap();
    assert!(install_profile_inode(&image, &parent, &dangling).is_err());
    assert_eq!(fs::read_link(&dangling).unwrap(), PathBuf::from("missing"));
    assert_eq!(fs::read(&output).unwrap(), b"observed bytes");
    assert_eq!(fs::symlink_metadata(&output).unwrap().nlink(), 2);
}
