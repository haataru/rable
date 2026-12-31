//! Explicit data-only capture for one exact original single-frame model.
//! This is not the original Build policy or a publisher for executable files.
//! Ordinary, Pop and Replace still require their original controlled native
//! observation; Mixed remains the original separate model-only Build route.
use super::{
    OwnO0Error, OwnO0OriginalSingleTypedSequenceModelArtifact, Route, VerifiedSequenceModule,
};
use std::{
    collections::BTreeSet,
    fs::{self, File, OpenOptions},
    io::Write,
    os::{
        fd::AsRawFd,
        unix::fs::{FileExt, MetadataExt, OpenOptionsExt, PermissionsExt},
    },
    path::{Component, Path, PathBuf},
};

const DIRECTORY_NOFOLLOW: i32 = 0o200000 | 0o400000;
const NOFOLLOW: i32 = 0o400000;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum OwnO0SingleTypedSequenceCaptureError {
    BindingRejected(OwnO0Error),
    OutputRejected(String),
}
impl std::fmt::Display for OwnO0SingleTypedSequenceCaptureError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::BindingRejected(why) => write!(f, "single typed-sequence capture: {why}"),
            Self::OutputRejected(why) => {
                write!(f, "single typed-sequence data capture rejected: {why}")
            }
        }
    }
}
impl std::error::Error for OwnO0SingleTypedSequenceCaptureError {}
type Error = OwnO0SingleTypedSequenceCaptureError;
type R<T> = Result<T, Error>;
fn output(why: impl std::fmt::Display) -> Error {
    Error::OutputRejected(why.to_string())
}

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
fn checked_uid() -> R<u32> {
    let status = fs::read_to_string("/proc/self/status").map_err(output)?;
    let raw = status
        .lines()
        .find_map(|line| line.strip_prefix("Uid:"))
        .ok_or_else(|| output("output uid record absent"))?;
    let ids = raw
        .split_whitespace()
        .map(str::parse::<u32>)
        .collect::<Result<Vec<_>, _>>()
        .map_err(output)?;
    match ids.as_slice() {
        [_, effective, _, filesystem] if effective == filesystem => Ok(*effective),
        _ => Err(output("output effective/filesystem owner differs")),
    }
}
fn fd_path(file: &File) -> PathBuf {
    PathBuf::from(format!("/proc/self/fd/{}", file.as_raw_fd()))
}

/// Output capability for an existing canonical absolute private Linux
/// directory, owned by the process's effective/filesystem uid, exact mode0700.
/// All writes are confined to its held inode and a single new leaf.
/// Named directory identity is checked before staging and immediately before
/// the final hard link. This is not protection against the same uid, a
/// privileged actor, or hostile mounts. Concurrent ancestor renaming after
/// the final check does not redirect operations to the new named directory;
/// the held directory inode remains the anchor.
pub struct OwnO0SingleTypedSequenceOutputDirectory {
    named: PathBuf,
    held: File,
    id: Id,
}
impl OwnO0SingleTypedSequenceOutputDirectory {
    pub fn open_private(path: &Path) -> R<Self> {
        if !path.is_absolute() || fs::canonicalize(path).map_err(output)? != path {
            return Err(output("output requires canonical absolute directory"));
        }
        let held = OpenOptions::new()
            .read(true)
            .custom_flags(DIRECTORY_NOFOLLOW)
            .open(path)
            .map_err(output)?;
        let this = Self {
            named: path.to_owned(),
            id: Id::of(&held.metadata().map_err(output)?),
            held,
        };
        this.check()?;
        Ok(this)
    }
    fn anchor(&self) -> PathBuf {
        fd_path(&self.held)
    }
    fn check(&self) -> R<()> {
        let held = self.held.metadata().map_err(output)?;
        let named = fs::symlink_metadata(&self.named).map_err(output)?;
        let anchor = fs::metadata(self.anchor()).map_err(output)?;
        if !held.is_dir()
            || !named.is_dir()
            || !anchor.is_dir()
            || !self.id.directory_matches(Id::of(&held))
            || !self.id.directory_matches(Id::of(&named))
            || !self.id.directory_matches(Id::of(&anchor))
            || self.id.uid != checked_uid()?
            || self.id.mode & 0o7777 != 0o700
            || fs::canonicalize(&self.named).map_err(output)? != self.named
        {
            return Err(output(
                "output private directory identity/owner/mode differs",
            ));
        }
        Ok(())
    }
    fn new_leaf(&self, leaf: &str) -> R<PathBuf> {
        self.check()?;
        let mut cs = Path::new(leaf).components();
        if !matches!((cs.next(), cs.next()), (Some(Component::Normal(_)), None))
            || leaf.contains('/')
            || leaf.contains('\\')
            || leaf.contains('\0')
        {
            return Err(output("output requires a single destination leaf"));
        }
        let destination = self.anchor().join(leaf);
        match fs::symlink_metadata(&destination) {
            Ok(_) => Err(output("output already exists")),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(destination),
            Err(e) => Err(output(e)),
        }
    }
}

// This private stage accepts only image data and the replay closure supplied
// by the two original retained immutable artifact implementations. No
// external bytes or independent publication token can reach this type.
struct Staged<'a> {
    image: &'a [u8],
    replay: &'a dyn Fn() -> Result<(), OwnO0Error>,
    root: &'a OwnO0SingleTypedSequenceOutputDirectory,
    destination: PathBuf,
    temporary: tempfile::TempDir,
    directory: File,
    directory_id: Id,
    file: File,
    image_id: Id,
}
impl<'a> Staged<'a> {
    fn prepare(
        image: &'a [u8],
        replay: &'a dyn Fn() -> Result<(), OwnO0Error>,
        root: &'a OwnO0SingleTypedSequenceOutputDirectory,
        leaf: &str,
    ) -> R<Self> {
        replay().map_err(Error::BindingRejected)?;
        let destination = root.new_leaf(leaf)?;
        let temporary = tempfile::Builder::new()
            .prefix(".rable-typed-data-")
            .permissions(fs::Permissions::from_mode(0o700))
            .tempdir_in(root.anchor())
            .map_err(output)?;
        fs::set_permissions(temporary.path(), fs::Permissions::from_mode(0o700)).map_err(output)?;
        let directory = OpenOptions::new()
            .read(true)
            .custom_flags(DIRECTORY_NOFOLLOW)
            .open(temporary.path())
            .map_err(output)?;
        let path = fd_path(&directory).join("program");
        let mut file = OpenOptions::new()
            .read(true)
            .write(true)
            .create_new(true)
            .mode(0o600)
            .custom_flags(NOFOLLOW)
            .open(&path)
            .map_err(output)?;
        file.set_permissions(fs::Permissions::from_mode(0o600))
            .map_err(output)?;
        file.write_all(image)
            .and_then(|_| file.flush())
            .map_err(output)?;
        let directory_id = Id::of(&directory.metadata().map_err(output)?);
        let image_id = Id::of(&file.metadata().map_err(output)?);
        let this = Self {
            image,
            replay,
            root,
            destination,
            temporary,
            directory,
            directory_id,
            file,
            image_id,
        };
        this.check()?;
        Ok(this)
    }
    fn path(&self) -> PathBuf {
        fd_path(&self.directory).join("program")
    }
    fn check_identity(&self) -> R<()> {
        self.root.check()?;
        let dir = self.directory.metadata().map_err(output)?;
        let named_dir = fs::symlink_metadata(self.temporary.path()).map_err(output)?;
        let held = self.file.metadata().map_err(output)?;
        let named = fs::symlink_metadata(self.path()).map_err(output)?;
        if !dir.is_dir()
            || !named_dir.is_dir()
            || Id::of(&dir) != self.directory_id
            || Id::of(&named_dir) != self.directory_id
            || self.directory_id.mode & 0o7777 != 0o700
            || self.directory_id.uid != self.root.id.uid
            || self.directory_id.dev != self.root.id.dev
            || self.temporary.path().parent() != Some(self.root.anchor().as_path())
            || self.destination.parent() != Some(self.root.anchor().as_path())
            || !held.is_file()
            || !named.is_file()
            || Id::of(&held) != self.image_id
            || Id::of(&named) != self.image_id
            || self.image_id.uid != self.directory_id.uid
            || self.image_id.dev != self.directory_id.dev
            || self.image_id.mode & 0o7777 != 0o600
            || self.image_id.links != 1
            || self.image_id.len != self.image.len() as u64
        {
            return Err(output("staged data identity/extent/mode differs"));
        }
        let inventory = fs::read_dir(fd_path(&self.directory))
            .map_err(output)?
            .map(|entry| entry.map(|e| e.file_name()).map_err(output))
            .collect::<R<BTreeSet<_>>>()?;
        if inventory != [std::ffi::OsString::from("program")].into() {
            return Err(output("staged data inventory differs"));
        }
        Ok(())
    }
    fn check(&self) -> R<()> {
        self.check_identity()?;
        let mut actual = vec![0; self.image.len()];
        self.file.read_exact_at(&mut actual, 0).map_err(output)?;
        if actual != self.image {
            return Err(output("staged exact data readback differs"));
        }
        self.check_identity()
    }
    fn install(self) -> R<()> {
        self.check()?;
        (self.replay)().map_err(Error::BindingRejected)?;
        self.check()?;
        fs::hard_link(self.path(), &self.destination)
            .map_err(|why| output(format!("atomic no-clobber data capture: {why}")))?;
        // Final fallible step is the atomic hard link. Drop removes only the
        // private stage name; the resulting file has no execute bits.
        Ok(())
    }
}

pub(in crate::o0) fn capture(
    image: &[u8],
    root: &OwnO0SingleTypedSequenceOutputDirectory,
    leaf: &str,
    replay: &dyn Fn() -> Result<(), OwnO0Error>,
) -> R<()> {
    Staged::prepare(image, replay, root, leaf)?.install()
}
impl OwnO0OriginalSingleTypedSequenceModelArtifact<'_, '_> {
    /// Capture this exact already-closed model data as a new mode0600 file.
    /// Requires the original proof and route and a held private destination
    /// directory. Every original finite source/byte/CPU/owner history is
    /// replayed before staging and immediately before no-clobber installation.
    /// No executable authority, raw byte/path return, native process, fallback,
    /// new emission, runtime compilation or linkage.
    pub fn capture_nonexecuting(
        &self,
        proof: &VerifiedSequenceModule,
        route: Route,
        root: &OwnO0SingleTypedSequenceOutputDirectory,
        leaf: &str,
    ) -> R<()> {
        self.report
            .check_proof_identity(proof, route)
            .map_err(Error::BindingRejected)?;
        (self.access.capture)(root, leaf)
    }
}

// Test-only controls for the exact actual artifact families. Never a raw-code
// fixture: callers supply their real independently sealed closed image and
// original replay. Every destination is owned by this test's TempDir.
#[cfg(test)]
pub(in crate::o0) fn exercise_stage_controls(
    image: &[u8],
    replay: &dyn Fn() -> Result<(), OwnO0Error>,
) {
    use std::os::unix::fs::symlink;
    let outer = tempfile::tempdir().unwrap();
    let dir = outer.path().join("private");
    let swapped = outer.path().join("swapped");
    fs::create_dir(&dir).unwrap();
    fs::set_permissions(&dir, fs::Permissions::from_mode(0o700)).unwrap();
    let root = OwnO0SingleTypedSequenceOutputDirectory::open_private(&dir).unwrap();
    let input = dir.join("input");
    fs::write(&input, b"unchanged").unwrap();
    let input_id = Id::of(&fs::symlink_metadata(&input).unwrap());
    let stage = Staged::prepare(image, replay, &root, "exact").unwrap();
    let expected = stage.image_id;
    stage.install().unwrap();
    let exact = dir.join("exact");
    assert_eq!(Id::of(&fs::symlink_metadata(&exact).unwrap()), expected);
    assert_eq!(fs::read(&exact).unwrap(), image);
    assert!(
        matches!(Staged::prepare(image,replay,&root,"exact"),Err(Error::OutputRejected(e)) if e.contains("already exists"))
    );
    let stage = Staged::prepare(image, replay, &root, "out").unwrap();
    stage.file.write_all_at(&[image[0] ^ 1], 0).unwrap();
    assert!(matches!(stage.install(),Err(Error::OutputRejected(e)) if e.contains("readback")));
    let stage = Staged::prepare(image, replay, &root, "out").unwrap();
    stage.file.write_all_at(&[0], image.len() as u64).unwrap();
    assert!(stage.install().is_err());
    let stage = Staged::prepare(image, replay, &root, "out").unwrap();
    stage
        .file
        .set_permissions(fs::Permissions::from_mode(0o400))
        .unwrap();
    assert!(stage.install().is_err());
    let stage = Staged::prepare(image, replay, &root, "out").unwrap();
    let alias = dir.join("alias");
    fs::hard_link(stage.path(), &alias).unwrap();
    assert!(stage.install().is_err());
    fs::remove_file(&alias).unwrap();
    let stage = Staged::prepare(image, replay, &root, "out").unwrap();
    let displaced = stage.temporary.path().join("displaced");
    fs::rename(stage.path(), &displaced).unwrap();
    let mut replacement = OpenOptions::new()
        .create_new(true)
        .write(true)
        .mode(0o600)
        .open(stage.path())
        .unwrap();
    replacement
        .set_permissions(fs::Permissions::from_mode(0o600))
        .unwrap();
    replacement.write_all(image).unwrap();
    drop(replacement);
    assert!(stage.install().is_err());
    let stage = Staged::prepare(image, replay, &root, "out").unwrap();
    fs::rename(stage.path(), stage.temporary.path().join("displaced")).unwrap();
    symlink("displaced", stage.path()).unwrap();
    assert!(stage.install().is_err());
    let stage = Staged::prepare(image, replay, &root, "out").unwrap();
    fs::write(stage.temporary.path().join("extra"), b"extra").unwrap();
    assert!(stage.install().is_err());
    // Rejected late occupant is never overwritten.
    let stage = Staged::prepare(image, replay, &root, "out").unwrap();
    fs::write(dir.join("out"), b"late").unwrap();
    assert!(stage.install().is_err());
    assert_eq!(fs::read(dir.join("out")).unwrap(), b"late");
    fs::remove_file(dir.join("out")).unwrap();
    // Simulate a changed prelink binding while still running the exact
    // original comparator both times. The final leaf must stay absent.
    let calls = std::cell::Cell::new(0);
    let fail_second = || {
        replay()?;
        calls.set(calls.get() + 1);
        if calls.get() == 2 {
            return Err(OwnO0Error::BindingRejected(
                "fixture prelink proof rejected".into(),
            ));
        }
        Ok(())
    };
    let stage = Staged::prepare(image, &fail_second, &root, "out").unwrap();
    assert!(
        matches!(stage.install(),Err(Error::BindingRejected(OwnO0Error::BindingRejected(e))) if e=="fixture prelink proof rejected")
    );
    assert_eq!(calls.get(), 2);
    assert!(!dir.join("out").exists());
    // A replacement named directory must not receive the staged image.
    let stage = Staged::prepare(image, replay, &root, "out").unwrap();
    fs::rename(&dir, &swapped).unwrap();
    fs::create_dir(&dir).unwrap();
    fs::set_permissions(&dir, fs::Permissions::from_mode(0o700)).unwrap();
    assert!(stage.install().is_err());
    assert_eq!(fs::read_dir(&dir).unwrap().count(), 0);
    assert!(!swapped.join("out").exists());
    assert_eq!(
        Id::of(&fs::symlink_metadata(swapped.join("input")).unwrap()),
        input_id
    );
    assert_eq!(fs::read(swapped.join("input")).unwrap(), b"unchanged");
    assert_eq!(fs::read_dir(&swapped).unwrap().count(), 2);
}
