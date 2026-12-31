//! Test-only same-parent file metadata exercise, never a Build producer.
//! Legacy policy audit:
//! - ordinary: typed_sequence::ModelMatched::controlled before Validated::publish;
//! - Pop/Replace: typed_mutation_gate::build_typed_mutation_elf requires
//!   the controlled normal child and native status before 0500 hard-link;
//! - Mixed: typed_mutation_gate::build_mixed_mutation_elf is model-only but
//!   emits a real 0500 Build artifact. Its original policy is not changed.
//!
//! The private 0600 fixture below grants none of those authorities. It only
//! checks the exact source-bound immutable data, staging and inode policy.
//! Like the legacy producer, this is a trusted fixture directory, not a
//! sandbox against adversarial concurrent directory replacement.
use std::{
    fs::{self, File, OpenOptions},
    io::Write,
    os::unix::fs::{FileExt, MetadataExt, OpenOptionsExt, PermissionsExt, symlink},
    path::{Path, PathBuf},
};
type R<T> = Result<T, String>;
fn err(e: impl std::fmt::Display) -> String {
    e.to_string()
}

#[derive(Clone, Copy)]
enum Leaf {
    Output,
    Input,
    Existing,
    InputAlias,
    Dangling,
    Directory,
    StageAlias,
}
impl Leaf {
    fn name(self) -> &'static str {
        match self {
            Self::Output => "output",
            Self::Input => "input.rb",
            Self::Existing => "existing",
            Self::InputAlias => "input-alias",
            Self::Dangling => "dangling",
            Self::Directory => "directory",
            Self::StageAlias => "stage-alias",
        }
    }
}
#[derive(Clone, Copy)]
enum Change {
    None,
    Bytes,
    Extent,
    Permission,
    Alias,
    NamedReplacement,
    NamedSymlink,
    LateOccupant,
}

struct Fixture {
    directory: tempfile::TempDir,
    held: File,
    input_bytes: Vec<u8>,
    input_identity: (u64, u64, u64, u32),
}
impl Fixture {
    fn new(source: &str) -> R<Self> {
        let directory = tempfile::tempdir().map_err(err)?;
        fs::set_permissions(directory.path(), fs::Permissions::from_mode(0o700)).map_err(err)?;
        let held = File::open(directory.path()).map_err(err)?;
        let input = directory.path().join(Leaf::Input.name());
        fs::write(&input, source.as_bytes()).map_err(err)?;
        fs::hard_link(&input, directory.path().join(Leaf::InputAlias.name())).map_err(err)?;
        fs::write(directory.path().join(Leaf::Existing.name()), b"unchanged").map_err(err)?;
        symlink("missing", directory.path().join(Leaf::Dangling.name())).map_err(err)?;
        fs::create_dir(directory.path().join(Leaf::Directory.name())).map_err(err)?;
        let m = fs::symlink_metadata(&input).map_err(err)?;
        let this = Self {
            directory,
            held,
            input_bytes: source.as_bytes().to_vec(),
            input_identity: (m.dev(), m.ino(), m.nlink(), m.mode()),
        };
        this.check_root()?;
        Ok(this)
    }
    fn path(&self, leaf: Leaf) -> PathBuf {
        self.directory.path().join(leaf.name())
    }
    fn check_root(&self) -> R<()> {
        exact_directory(&self.held, self.directory.path())?;
        for leaf in [Leaf::Input, Leaf::InputAlias] {
            let path = self.path(leaf);
            let m = fs::symlink_metadata(&path).map_err(err)?;
            if !m.is_file()
                || (m.dev(), m.ino(), m.nlink(), m.mode()) != self.input_identity
                || fs::read(&path).map_err(err)? != self.input_bytes
            {
                return Err("fixture input changed".into());
            }
        }
        if fs::read(self.path(Leaf::Existing)).map_err(err)? != b"unchanged"
            || fs::read_link(self.path(Leaf::Dangling)).map_err(err)? != Path::new("missing")
            || !fs::symlink_metadata(self.path(Leaf::Directory))
                .map_err(err)?
                .is_dir()
        {
            return Err("fixture preexisting leaves changed".into());
        }
        Ok(())
    }
    fn empty_output(&self) -> bool {
        matches!(fs::symlink_metadata(self.path(Leaf::Output)),Err(e) if e.kind()==std::io::ErrorKind::NotFound)
    }
}

fn exact_directory(held: &File, path: &Path) -> R<()> {
    let a = held.metadata().map_err(err)?;
    let b = fs::symlink_metadata(path).map_err(err)?;
    if !a.is_dir()
        || !b.is_dir()
        || a.dev() != b.dev()
        || a.ino() != b.ino()
        || a.mode() != b.mode()
        || a.mode() & 0o7777 != 0o700
    {
        return Err("fixture retained directory identity differs".into());
    }
    Ok(())
}
fn exact_file(held: &File, path: &Path, bytes: &[u8], links: u64) -> R<()> {
    let identity = || -> R<()> {
        let a = held.metadata().map_err(err)?;
        let b = fs::symlink_metadata(path).map_err(err)?;
        if !a.is_file()
            || !b.is_file()
            || a.dev() != b.dev()
            || a.ino() != b.ino()
            || a.nlink() != links
            || b.nlink() != links
            || a.len() != bytes.len() as u64
            || b.len() != a.len()
            || a.mode() != b.mode()
            || a.mode() & 0o7777 != 0o600
        {
            return Err("fixture staged extent, identity, link count or mode differs".into());
        }
        Ok(())
    };
    identity()?;
    let mut readback = vec![0; bytes.len()];
    held.read_exact_at(&mut readback, 0).map_err(err)?;
    if readback != bytes {
        return Err("fixture staged exact bytes differ".into());
    }
    identity()
}

fn stage(
    fixture: &Fixture,
    leaf: Leaf,
    bytes: &[u8],
    check_binding: impl Fn() -> R<()>,
    change: Change,
) -> R<()> {
    // Reject detached proof/route/image before creating any staged file.
    check_binding()?;
    fixture.check_root()?;
    let output = crate::typed_profile_destination::destination(&fixture.path(leaf))?;
    if output.parent()
        != Some(
            fixture
                .directory
                .path()
                .canonicalize()
                .map_err(err)?
                .as_path(),
        )
    {
        return Err("fixture output not in owned directory".into());
    }
    let dir = tempfile::Builder::new()
        .prefix(".rable-metadata-fixture-")
        .tempdir_in(fixture.directory.path())
        .map_err(err)?;
    fs::set_permissions(dir.path(), fs::Permissions::from_mode(0o700)).map_err(err)?;
    let held_dir = File::open(dir.path()).map_err(err)?;
    let path = dir.path().join("non-executing-model");
    let mut file = OpenOptions::new()
        .read(true)
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(&path)
        .map_err(err)?;
    file.set_permissions(fs::Permissions::from_mode(0o600))
        .map_err(err)?;
    file.write_all(bytes)
        .and_then(|_| file.flush())
        .map_err(err)?;
    let check = || -> R<()> {
        fixture.check_root()?;
        exact_directory(&held_dir, dir.path())?;
        exact_file(&file, &path, bytes, 1)
    };
    check()?;
    // Deliberate mutations only in this fixture-owned directory. No generated
    // process is ever started and every staged regular-file mode excludes X.
    match change {
        Change::None => {}
        Change::Bytes => file.write_all_at(&[bytes[0] ^ 1], 0).map_err(err)?,
        Change::Extent => file.write_all_at(&[0], bytes.len() as u64).map_err(err)?,
        Change::Permission => file
            .set_permissions(fs::Permissions::from_mode(0o400))
            .map_err(err)?,
        Change::Alias => fs::hard_link(&path, fixture.path(Leaf::StageAlias)).map_err(err)?,
        Change::NamedReplacement => {
            fs::rename(&path, dir.path().join("displaced")).map_err(err)?;
            let mut other = OpenOptions::new()
                .create_new(true)
                .write(true)
                .mode(0o600)
                .open(&path)
                .map_err(err)?;
            other
                .set_permissions(fs::Permissions::from_mode(0o600))
                .map_err(err)?;
            other.write_all(bytes).map_err(err)?;
        }
        Change::NamedSymlink => {
            fs::rename(&path, dir.path().join("displaced")).map_err(err)?;
            symlink("displaced", &path).map_err(err)?;
        }
        Change::LateOccupant => fs::write(&output, b"late").map_err(err)?,
    }
    check()?;
    // Second original proof+same immutable data replay, immediately before
    // the final same-inode readback and sole atomic no-clobber hard link.
    check_binding()?;
    check()?;
    fs::hard_link(&path, &output).map_err(|why| format!("fixture no-clobber link: {why}"))?;
    // This post-link validation belongs to the test fixture, NOT production
    // publication. The 0600 file is cleaned with its private fixture.
    exact_file(&file, &output, bytes, 2)?;
    drop(file);
    drop(held_dir);
    dir.close().map_err(err)?;
    let published = File::open(&output).map_err(err)?;
    exact_file(&published, &output, bytes, 1)?;
    fixture.check_root()
}

// Called only by the two concrete original immutable artifact test modules.
// No user path or arbitrary writer exists outside this test helper.
pub(super) fn exercise(source: &str, bytes: &[u8], check_binding: impl Fn() -> R<()>) {
    let fixture = Fixture::new(source).unwrap();
    let count = fs::read_dir(fixture.directory.path()).unwrap().count();
    for leaf in [
        Leaf::Input,
        Leaf::Existing,
        Leaf::InputAlias,
        Leaf::Dangling,
        Leaf::Directory,
    ] {
        assert!(
            stage(&fixture, leaf, bytes, &check_binding, Change::None)
                .unwrap_err()
                .contains("already exists")
        );
        assert_eq!(
            fs::read_dir(fixture.directory.path()).unwrap().count(),
            count
        );
        assert!(fixture.empty_output());
        fixture.check_root().unwrap();
    }
    for (change, expected) in [
        (Change::Bytes, "exact bytes"),
        (Change::Extent, "staged extent"),
        (Change::Permission, "staged extent"),
        (Change::Alias, "link count"),
        (Change::NamedReplacement, "identity"),
        (Change::NamedSymlink, "identity"),
        (Change::LateOccupant, "no-clobber link"),
    ] {
        let fixture = Fixture::new(source).unwrap();
        assert!(
            stage(&fixture, Leaf::Output, bytes, &check_binding, change)
                .unwrap_err()
                .contains(expected)
        );
        if matches!(change, Change::LateOccupant) {
            assert_eq!(fs::read(fixture.path(Leaf::Output)).unwrap(), b"late");
        } else {
            assert!(fixture.empty_output());
        }
        fixture.check_root().unwrap();
    }
    // A changed proof/authority at the prelink check cannot leave a
    // published name, even after valid initial binding and staging.
    let fixture = Fixture::new(source).unwrap();
    let calls = std::cell::Cell::new(0);
    assert!(
        stage(
            &fixture,
            Leaf::Output,
            bytes,
            || {
                calls.set(calls.get() + 1);
                check_binding()?;
                if calls.get() == 2 {
                    return Err("fixture prelink proof rejected".into());
                }
                Ok(())
            },
            Change::None
        )
        .unwrap_err()
        .contains("prelink proof rejected")
    );
    assert_eq!(calls.get(), 2);
    assert!(fixture.empty_output());
    fixture.check_root().unwrap();
    let fixture = Fixture::new(source).unwrap();
    let calls = std::cell::Cell::new(0);
    stage(
        &fixture,
        Leaf::Output,
        bytes,
        || {
            calls.set(calls.get() + 1);
            check_binding()
        },
        Change::None,
    )
    .unwrap();
    assert_eq!(calls.get(), 2);
    assert_eq!(fs::read(fixture.path(Leaf::Output)).unwrap(), bytes);
    let meta = fs::symlink_metadata(fixture.path(Leaf::Output)).unwrap();
    assert_eq!(meta.mode() & 0o7777, 0o600);
    assert_eq!(meta.nlink(), 1);
    assert!(
        stage(&fixture, Leaf::Output, bytes, &check_binding, Change::None)
            .unwrap_err()
            .contains("already exists")
    );
    assert_eq!(fs::read(fixture.path(Leaf::Output)).unwrap(), bytes);
    fixture.check_root().unwrap();
}

pub(super) fn rejects_before_staging(source: &str, bytes: &[u8], bad_binding: impl Fn() -> R<()>) {
    let fixture = Fixture::new(source).unwrap();
    let count = fs::read_dir(fixture.directory.path()).unwrap().count();
    assert!(stage(&fixture, Leaf::Output, bytes, bad_binding, Change::None).is_err());
    assert_eq!(
        fs::read_dir(fixture.directory.path()).unwrap().count(),
        count
    );
    assert!(fixture.empty_output());
    fixture.check_root().unwrap();
}
