use super::*;
use std::{
    fs::{self, File, OpenOptions},
    io::Write,
    os::unix::fs::{FileExt, MetadataExt, OpenOptionsExt, PermissionsExt, symlink},
    path::{Component, Path, PathBuf},
};

// Original byte_buffer_cli::Build verifies the original source/proof and
// independent reference, emits in a same-parent temporary directory, then
// hard-links without clobbering. It has no native-run prerequisite (Run and
// Validate are separate policy). This private fixture is only a Build
// metadata rehearsal, not an executable publisher or CLI route. All paths
// belong to our own test directory. Never set executable permissions.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Id {
    dev: u64,
    ino: u64,
    uid: u32,
    mode: u32,
    links: u64,
    len: u64,
}
impl Id {
    fn of(m: &fs::Metadata) -> Self {
        Self {
            dev: m.dev(),
            ino: m.ino(),
            uid: m.uid(),
            mode: m.mode(),
            links: m.nlink(),
            len: m.len(),
        }
    }
    fn directory_matches(self, other: Self) -> bool {
        (self.dev, self.ino, self.uid, self.mode) == (other.dev, other.ino, other.uid, other.mode)
    }
}
fn io_error(e: std::io::Error) -> String {
    err(&format!("private Build metadata: {e}"))
}

struct FixtureRoot {
    temporary: tempfile::TempDir,
    held: File,
    id: Id,
}
impl FixtureRoot {
    fn new() -> R<Self> {
        let temporary = tempfile::Builder::new()
            .prefix("rable-byte-build-metadata-fixture-")
            .permissions(fs::Permissions::from_mode(0o700))
            .tempdir()
            .map_err(io_error)?;
        fs::set_permissions(temporary.path(), fs::Permissions::from_mode(0o700))
            .map_err(io_error)?;
        let held = OpenOptions::new()
            .read(true)
            .custom_flags(0o200000 | 0o400000)
            .open(temporary.path())
            .map_err(io_error)?;
        let id = Id::of(&held.metadata().map_err(io_error)?);
        let root = Self {
            temporary,
            held,
            id,
        };
        root.check()?;
        Ok(root)
    }
    fn check(&self) -> R<()> {
        let held = self.held.metadata().map_err(io_error)?;
        let named = fs::symlink_metadata(self.temporary.path()).map_err(io_error)?;
        if !held.is_dir()
            || !named.is_dir()
            || !self.id.directory_matches(Id::of(&held))
            || !self.id.directory_matches(Id::of(&named))
            || self.id.mode & 0o7777 != 0o700
        {
            return Err(err("private Build fixture directory identity differs"));
        }
        Ok(())
    }
    fn destination(&self, leaf: &str) -> R<PathBuf> {
        self.check()?;
        let mut components = Path::new(leaf).components();
        if !matches!(
            (components.next(), components.next()),
            (Some(Component::Normal(_)), None)
        ) || leaf.contains('/')
        {
            return Err(err(
                "private Build fixture requires a single destination leaf",
            ));
        }
        Ok(self.temporary.path().join(leaf))
    }
    fn inventory(&self) -> R<BTreeSet<String>> {
        self.check()?;
        fs::read_dir(self.temporary.path())
            .map_err(io_error)?
            .map(|e| {
                e.map(|e| e.file_name().to_string_lossy().into_owned())
                    .map_err(io_error)
            })
            .collect()
    }
    fn input(&self) -> PathBuf {
        self.temporary.path().join("input.rb")
    }
}

// Existing same-parent create_new/readback/held-vs-named metadata and
// no-clobber hard-link mechanisms, with deliberately nonexecuting mode0600.
// The original immutable image is never handed out by this type.
struct Staged<'a, 'p> {
    artifact: &'a Artifact<'p>,
    root: &'a FixtureRoot,
    destination: PathBuf,
    temporary: tempfile::TempDir,
    directory: File,
    directory_id: Id,
    file: File,
    path: PathBuf,
    image_id: Id,
}
impl<'a, 'p> Staged<'a, 'p> {
    fn prepare(
        artifact: &'a Artifact<'p>,
        proof: &VerifiedByteBuffer,
        root: &'a FixtureRoot,
        leaf: &str,
    ) -> R<Self> {
        // Original model and proof are checked before any stage is created;
        // no fresh compiler/linker, no native validation or fallback.
        artifact.replay(proof)?;
        let destination = root.destination(leaf)?;
        let temporary = tempfile::Builder::new()
            .prefix(".rable-byte-build-metadata-")
            .permissions(fs::Permissions::from_mode(0o700))
            .tempdir_in(root.temporary.path())
            .map_err(io_error)?;
        fs::set_permissions(temporary.path(), fs::Permissions::from_mode(0o700))
            .map_err(io_error)?;
        let directory = OpenOptions::new()
            .read(true)
            .custom_flags(0o200000 | 0o400000)
            .open(temporary.path())
            .map_err(io_error)?;
        let path = temporary.path().join("program");
        let mut file = OpenOptions::new()
            .read(true)
            .write(true)
            .create_new(true)
            .mode(0o600)
            .custom_flags(0o400000)
            .open(&path)
            .map_err(io_error)?;
        file.write_all(&artifact.image)
            .and_then(|_| file.flush())
            .map_err(io_error)?;
        file.set_permissions(fs::Permissions::from_mode(0o600))
            .map_err(io_error)?;
        let directory_id = Id::of(&directory.metadata().map_err(io_error)?);
        let image_id = Id::of(&file.metadata().map_err(io_error)?);
        let result = Self {
            artifact,
            root,
            destination,
            temporary,
            directory,
            directory_id,
            file,
            path,
            image_id,
        };
        result.check()?;
        Ok(result)
    }

    fn check_identity(&self) -> R<()> {
        self.root.check()?;
        let directory = self.directory.metadata().map_err(io_error)?;
        let named_dir = fs::symlink_metadata(self.temporary.path()).map_err(io_error)?;
        let held = self.file.metadata().map_err(io_error)?;
        let named = fs::symlink_metadata(&self.path).map_err(io_error)?;
        if !directory.is_dir()
            || !named_dir.is_dir()
            || Id::of(&directory) != self.directory_id
            || Id::of(&named_dir) != self.directory_id
            || self.directory_id.mode & 0o7777 != 0o700
            || self.directory_id.uid != self.root.id.uid
            || self.temporary.path().parent() != Some(self.root.temporary.path())
            || self.destination.parent() != Some(self.root.temporary.path())
            || !held.is_file()
            || !named.is_file()
            || Id::of(&held) != self.image_id
            || Id::of(&named) != self.image_id
            || self.image_id.mode & 0o7777 != 0o600
            || self.image_id.uid != self.directory_id.uid
            || self.image_id.links != 1
            || self.image_id.len != self.artifact.image.len() as u64
        {
            return Err(err(
                "private Build staged inode/extent/nonexecute permissions differ",
            ));
        }
        let inventory = fs::read_dir(self.temporary.path())
            .map_err(io_error)?
            .map(|e| e.map(|e| e.file_name()).map_err(io_error))
            .collect::<R<BTreeSet<_>>>()?;
        if inventory != [std::ffi::OsString::from("program")].into() {
            return Err(err("private Build stage inventory differs"));
        }
        Ok(())
    }
    fn check(&self) -> R<()> {
        self.artifact.seals()?;
        self.check_identity()?;
        let mut actual = vec![0; self.artifact.image.len()];
        self.file.read_exact_at(&mut actual, 0).map_err(io_error)?;
        if actual != self.artifact.image {
            return Err(err(
                "private Build staged readback differs from exact retained image",
            ));
        }
        self.check_identity()
    }
    fn install(self, artifact: &Artifact<'_>, proof: &VerifiedByteBuffer) -> R<Id> {
        if !std::ptr::eq(self.artifact, artifact) || !std::ptr::eq(artifact.proof, proof) {
            return Err(err("private Build detached artifact/proof"));
        }
        // Independent same-image source/caller/support/loader/CPU/policy
        // replay immediately before atomic hardlink. No generated process.
        self.check()?;
        artifact.replay(proof)?;
        self.check()?;
        fs::hard_link(&self.path, &self.destination)
            .map_err(|why| err(&format!("private Build cannot publish: {why}")))?;
        // No fallible operation follows successful publication; dropping the
        // private stage removes its own name for the inode.
        Ok(self.image_id)
    }
}

fn verify_published(root: &FixtureRoot, leaf: &str, artifact: &Artifact<'_>, staged: Id) -> R<()> {
    let path = root.destination(leaf)?;
    let held = OpenOptions::new()
        .read(true)
        .custom_flags(0o400000)
        .open(&path)
        .map_err(io_error)?;
    let md = held.metadata().map_err(io_error)?;
    let named = fs::symlink_metadata(&path).map_err(io_error)?;
    let actual = Id::of(&md);
    let mut expected = staged;
    expected.links = 1;
    if !md.is_file()
        || !named.is_file()
        || actual != expected
        || Id::of(&named) != expected
        || actual.mode & 0o7777 != 0o600
    {
        return Err(err("private Build installed inode/extent/mode differs"));
    }
    let mut bytes = vec![0; artifact.image.len()];
    held.read_exact_at(&mut bytes, 0).map_err(io_error)?;
    if bytes != artifact.image
        || Id::of(&held.metadata().map_err(io_error)?) != expected
        || Id::of(&fs::symlink_metadata(&path).map_err(io_error)?) != expected
    {
        return Err(err("private Build installed exact image readback differs"));
    }
    root.check()
}

#[test]
fn original_byte_private_build_metadata_all_nine_exact_noexecute_no_launch() {
    for (mode, source) in [
        (Mode::Plain, Case::Closed.source()),
        (Mode::PlainIo, Case::IoWithEmptyOwner.source()),
        (Mode::Utf8, Case::OwningResult.source()),
        (Mode::Utf8Append, utf8_append_source()),
        (Mode::BulkOnly, Case::Append.source()),
        (
            Mode::PureIo,
            include_str!("../../../rable-mir/tests/fixtures/stdio/echo-byte.rb").into(),
        ),
        (Mode::Utf8Io, utf8_io_metadata::source()),
        (Mode::BulkIo, bulk_io_metadata::source()),
        (Mode::Utf8AppendIo, utf8_append_io_metadata::source()),
    ] {
        let proof = source_proof(&source);
        let artifact = Artifact::stage(&proof).unwrap();
        assert_eq!(artifact.mode, mode);
        let root = FixtureRoot::new().unwrap();
        fs::write(root.input(), source.as_bytes()).unwrap();
        let original_input = Id::of(&fs::symlink_metadata(root.input()).unwrap());
        let staged = Staged::prepare(&artifact, &proof, &root, "out").unwrap();
        let receipt = staged.install(&artifact, &proof).unwrap();
        verify_published(&root, "out", &artifact, receipt).unwrap();
        assert_eq!(
            root.inventory().unwrap(),
            ["input.rb".into(), "out".into()].into()
        );
        assert_eq!(fs::read(root.input()).unwrap(), source.as_bytes());
        assert_eq!(
            Id::of(&fs::symlink_metadata(root.input()).unwrap()),
            original_input
        );
        assert!(artifact.replay(&proof).is_ok());
        println!(
            "private Build metadata {mode:?}: exact {} held bytes, nonexecute 0600, atomic no-clobber and input unchanged",
            receipt.len
        );
    }
}

#[test]
fn original_byte_private_build_metadata_rejects_detached_stage_existing_and_alias_no_launch() {
    let source = Case::OwningResult.source();
    let proof = source_proof(&source);
    let other = source_proof(&source.replace("255", "254"));
    let mut a = Artifact::stage(&proof).unwrap();
    let b = Artifact::stage(&other).unwrap();
    assert_eq!(
        proof.observed_normal_observations(),
        other.observed_normal_observations()
    );
    let root = FixtureRoot::new().unwrap();
    fs::write(root.input(), source.as_bytes()).unwrap();
    let input_id = Id::of(&fs::symlink_metadata(root.input()).unwrap());
    let initial = root.inventory().unwrap();
    assert!(Staged::prepare(&a, &other, &root, "out").is_err());
    assert!(Staged::prepare(&a, &proof.clone(), &root, "out").is_err());
    assert!(Staged::prepare(&a, &proof, &root, "../out").is_err());
    assert_eq!(root.inventory().unwrap(), initial);
    a.image[0] ^= 1;
    assert!(Staged::prepare(&a, &proof, &root, "out").is_err());
    a.image[0] ^= 1;
    assert_eq!(root.inventory().unwrap(), initial);

    let stage = Staged::prepare(&a, &proof, &root, "out").unwrap();
    assert!(
        stage
            .install(&b, &other)
            .unwrap_err()
            .contains("detached artifact/proof")
    );
    assert_eq!(root.inventory().unwrap(), initial);
    let stage = Staged::prepare(&a, &proof, &root, "out").unwrap();
    stage.file.write_at(&[a.image[0] ^ 1], 0).unwrap();
    assert!(
        stage
            .install(&a, &proof)
            .unwrap_err()
            .contains("readback differs")
    );
    assert_eq!(root.inventory().unwrap(), initial);
    let stage = Staged::prepare(&a, &proof, &root, "out").unwrap();
    stage
        .file
        .set_permissions(fs::Permissions::from_mode(0o400))
        .unwrap();
    assert!(stage.install(&a, &proof).is_err());
    assert_eq!(root.inventory().unwrap(), initial);
    let stage = Staged::prepare(&a, &proof, &root, "out").unwrap();
    fs::hard_link(&stage.path, stage.temporary.path().join("alias")).unwrap();
    assert!(stage.install(&a, &proof).is_err());
    assert_eq!(root.inventory().unwrap(), initial);
    let stage = Staged::prepare(&a, &proof, &root, "out").unwrap();
    fs::rename(&stage.path, stage.temporary.path().join("old")).unwrap();
    fs::write(&stage.path, &a.image).unwrap();
    fs::set_permissions(&stage.path, fs::Permissions::from_mode(0o600)).unwrap();
    assert!(stage.install(&a, &proof).is_err());
    assert_eq!(root.inventory().unwrap(), initial);

    // Input alias, occupied regular file, symlink, dangling symlink, directory
    // and late occupant must all remain unchanged under atomic hardlink.
    let mut existing = root.inventory().unwrap();
    fs::write(root.destination("occupied").unwrap(), b"occupant").unwrap();
    symlink("input.rb", root.destination("alias").unwrap()).unwrap();
    symlink("missing", root.destination("dangling").unwrap()).unwrap();
    fs::create_dir(root.destination("directory").unwrap()).unwrap();
    existing.extend(["occupied", "alias", "dangling", "directory"].map(str::to_owned));
    for name in ["input.rb", "occupied", "alias", "dangling", "directory"] {
        let path = root.destination(name).unwrap();
        let before = Id::of(&fs::symlink_metadata(&path).unwrap());
        let stage = Staged::prepare(&a, &proof, &root, name).unwrap();
        assert!(
            stage
                .install(&a, &proof)
                .unwrap_err()
                .contains("cannot publish")
        );
        assert_eq!(Id::of(&fs::symlink_metadata(&path).unwrap()), before);
        assert_eq!(root.inventory().unwrap(), existing);
    }
    let stage = Staged::prepare(&a, &proof, &root, "late").unwrap();
    fs::write(root.destination("late").unwrap(), b"late occupant").unwrap();
    assert!(
        stage
            .install(&a, &proof)
            .unwrap_err()
            .contains("cannot publish")
    );
    existing.insert("late".into());
    assert_eq!(root.inventory().unwrap(), existing);
    assert_eq!(
        fs::read(root.destination("late").unwrap()).unwrap(),
        b"late occupant"
    );
    assert_eq!(
        fs::read(root.destination("occupied").unwrap()).unwrap(),
        b"occupant"
    );
    assert_eq!(
        fs::read_link(root.destination("alias").unwrap()).unwrap(),
        Path::new("input.rb")
    );
    assert_eq!(
        fs::read_link(root.destination("dangling").unwrap()).unwrap(),
        Path::new("missing")
    );
    assert_eq!(fs::read(root.input()).unwrap(), source.as_bytes());
    assert_eq!(
        Id::of(&fs::symlink_metadata(root.input()).unwrap()),
        input_id
    );
    assert!(a.replay(&proof).is_ok());
}
