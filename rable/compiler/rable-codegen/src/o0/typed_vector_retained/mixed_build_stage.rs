//! Private retained inode stage for the single original Mixed Build route.
//! No generic public publisher or bytes/path accessor. These are compiler-
//! owned directory operations, not protection against the same uid or root.
use super::{IMAGE_LIMIT, Retained};
use crate::o0::{experimental::OwnO0Error, single_vector_caller::mutation::StagePermit};
use std::{
    collections::BTreeSet,
    fs::{self, File, OpenOptions},
    io::Read,
    os::{
        fd::AsRawFd,
        unix::fs::{FileExt, MetadataExt, OpenOptionsExt, PermissionsExt},
    },
    path::{Component, Path, PathBuf},
};

const DIRECTORY_NOFOLLOW: i32 = 0o200000 | 0o400000;
const NOFOLLOW: i32 = 0o400000;
const PREFIX: &str = ".rable-own-o0-single-mixed-";
const PROGRAM: &str = "program";

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum OwnO0SingleMixedBuildError {
    BindingRejected(OwnO0Error),
    OutputRejected(String),
}
impl std::fmt::Display for OwnO0SingleMixedBuildError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::BindingRejected(why) => write!(f, "single Mixed Build: {why}"),
            Self::OutputRejected(why) => write!(f, "single Mixed Build output rejected: {why}"),
        }
    }
}
impl std::error::Error for OwnO0SingleMixedBuildError {}
type R<T> = Result<T, OwnO0SingleMixedBuildError>;
fn output(why: impl std::fmt::Display) -> OwnO0SingleMixedBuildError {
    OwnO0SingleMixedBuildError::OutputRejected(why.to_string())
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Identity {
    dev: u64,
    ino: u64,
    uid: u32,
    mode: u32,
    links: u64,
    len: u64,
}
impl Identity {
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
    fn same_dir(self, other: Self) -> bool {
        (self.dev, self.ino, self.uid, self.mode) == (other.dev, other.ino, other.uid, other.mode)
    }
    fn at_mode(self, mode: u32) -> Self {
        Self {
            mode: (self.mode & !0o7777) | mode,
            ..self
        }
    }
}
fn uid() -> R<u32> {
    let status = fs::read_to_string("/proc/self/status").map_err(output)?;
    let raw = status
        .lines()
        .find_map(|s| s.strip_prefix("Uid:"))
        .ok_or_else(|| output("effective/filesystem uid absent"))?;
    let ids = raw
        .split_whitespace()
        .map(str::parse::<u32>)
        .collect::<Result<Vec<_>, _>>()
        .map_err(output)?;
    match ids.as_slice() {
        [_, effective, _, filesystem] if effective == filesystem => Ok(*effective),
        _ => Err(output("effective/filesystem uid differs")),
    }
}
fn descriptor(file: &File) -> PathBuf {
    PathBuf::from(format!("/proc/self/fd/{}", file.as_raw_fd()))
}
fn compiler_descriptor(file: &File) -> PathBuf {
    PathBuf::from(format!(
        "/proc/{}/fd/{}",
        std::process::id(),
        file.as_raw_fd()
    ))
}

/// Separate held destination for original one-frame Mixed Build. Requires a
/// canonical absolute current-user private0700 directory and a single new
/// leaf. The held inode anchors writes even under ancestor renaming. Identity
/// checks fail closed before installation; this is not confinement against
/// deliberate races by the same uid, root or hostile mount changes.
pub struct OwnO0SingleMixedBuildDirectory {
    named: PathBuf,
    held: File,
    id: Identity,
}
impl OwnO0SingleMixedBuildDirectory {
    pub fn open_private(path: &Path) -> R<Self> {
        if !path.is_absolute() || fs::canonicalize(path).map_err(output)? != path {
            return Err(output("Mixed Build requires canonical absolute directory"));
        }
        let held = OpenOptions::new()
            .read(true)
            .custom_flags(DIRECTORY_NOFOLLOW)
            .open(path)
            .map_err(output)?;
        let this = Self {
            named: path.to_owned(),
            id: Identity::of(&held.metadata().map_err(output)?),
            held,
        };
        this.check()?;
        Ok(this)
    }
    fn anchor(&self) -> PathBuf {
        descriptor(&self.held)
    }
    fn check(&self) -> R<()> {
        let held = self.held.metadata().map_err(output)?;
        let named = fs::symlink_metadata(&self.named).map_err(output)?;
        let anchor = fs::metadata(self.anchor()).map_err(output)?;
        if !held.is_dir()
            || !named.is_dir()
            || !anchor.is_dir()
            || !self.id.same_dir(Identity::of(&held))
            || !self.id.same_dir(Identity::of(&named))
            || !self.id.same_dir(Identity::of(&anchor))
            || self.id.uid != uid()?
            || self.id.mode & 0o7777 != 0o700
            || fs::canonicalize(&self.named).map_err(output)? != self.named
        {
            return Err(output("Mixed Build directory identity/owner/mode differs"));
        }
        Ok(())
    }
    pub(in crate::o0) fn destination(&self, leaf: &str) -> R<Destination<'_>> {
        self.check()?;
        let mut cs = Path::new(leaf).components();
        if !matches!((cs.next(), cs.next()), (Some(Component::Normal(_)), None))
            || leaf.contains('/')
            || leaf.contains('\\')
            || leaf.contains('\0')
        {
            return Err(output("Mixed Build requires one destination leaf"));
        }
        let this = Destination {
            root: self,
            output: self.anchor().join(leaf),
        };
        this.check_absent()?;
        Ok(this)
    }
}

pub(in crate::o0) struct Destination<'a> {
    root: &'a OwnO0SingleMixedBuildDirectory,
    output: PathBuf,
}
// Held original identity, never an output or code-generation authority.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::o0) struct StageIdentity {
    directory: Identity,
    image: Identity,
}
impl Destination<'_> {
    fn check_absent(&self) -> R<()> {
        self.root.check()?;
        if self.output.parent() != Some(self.root.anchor().as_path()) {
            return Err(output("Mixed Build destination anchor differs"));
        }
        match fs::symlink_metadata(&self.output) {
            Ok(_) => Err(output("output already exists")),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
            Err(e) => Err(output(e)),
        }
    }
    /// Existing own linker, but directly in the held same-parent private
    /// stage. Its `as`/`ld` children consume compiler-owned object/runtime
    /// inputs only, and the linked output is never executed.
    pub(in crate::o0) fn link(&self, object: &[u8], runtime: &[u8]) -> Result<Retained, String> {
        self.check_absent().map_err(|why| why.to_string())?;
        let directory = tempfile::Builder::new()
            .prefix(PREFIX)
            .permissions(fs::Permissions::from_mode(0o700))
            .tempdir_in(self.root.anchor())
            .map_err(|why| why.to_string())?;
        fs::set_permissions(directory.path(), fs::Permissions::from_mode(0o700))
            .map_err(|why| why.to_string())?;
        let directory_file = OpenOptions::new()
            .read(true)
            .custom_flags(DIRECTORY_NOFOLLOW)
            .open(directory.path())
            .map_err(|why| why.to_string())?;
        let directory_id = Identity::of(&directory_file.metadata().map_err(|why| why.to_string())?);
        let named = fs::symlink_metadata(directory.path()).map_err(|why| why.to_string())?;
        if !named.is_dir()
            || !directory_id.same_dir(Identity::of(&named))
            || directory_id.uid != self.root.id.uid
            || directory_id.dev != self.root.id.dev
            || directory_id.mode & 0o7777 != 0o700
            || directory.path().parent() != Some(self.root.anchor().as_path())
        {
            return Err("Mixed Build original private stage directory differs".into());
        }
        // Explicit compiler PID: the compiler-owned linker child has its own
        // /proc/self/fd table. This path remains anchored to our held inode.
        let path = compiler_descriptor(&directory_file).join(PROGRAM);
        if fs::symlink_metadata(&path)
            .err()
            .is_none_or(|why| why.kind() != std::io::ErrorKind::NotFound)
        {
            return Err("Mixed Build unexpected original linker output".into());
        }
        crate::link_parts(object, Some(runtime), None, &path)?;
        let file = OpenOptions::new()
            .read(true)
            .custom_flags(NOFOLLOW)
            .open(&path)
            .map_err(|why| why.to_string())?;
        let meta = file.metadata().map_err(|why| why.to_string())?;
        let named = fs::symlink_metadata(&path).map_err(|why| why.to_string())?;
        if !meta.is_file()
            || !named.is_file()
            || Identity::of(&meta) != Identity::of(&named)
            || meta.uid() != self.root.id.uid
            || meta.dev() != self.root.id.dev
            || meta.nlink() != 1
            || meta.len() == 0
            || meta.len() > IMAGE_LIMIT
        {
            return Err("Mixed Build actual original linker inode differs".into());
        }
        file.set_permissions(fs::Permissions::from_mode(0o400))
            .map_err(|why| why.to_string())?;
        let mut bytes = Vec::new();
        (&file)
            .take(IMAGE_LIMIT + 1)
            .read_to_end(&mut bytes)
            .map_err(|why| why.to_string())?;
        let held = Retained {
            directory,
            directory_file,
            path,
            file,
            bytes,
        };
        self.bind(&held).map_err(|why| why.to_string())?;
        Ok(held)
    }
    fn stage_path(held: &Retained) -> PathBuf {
        descriptor(&held.directory_file).join(PROGRAM)
    }
    pub(in crate::o0) fn bind(&self, held: &Retained) -> R<StageIdentity> {
        let id = StageIdentity {
            directory: Identity::of(&held.directory_file.metadata().map_err(output)?),
            image: Identity::of(&held.file.metadata().map_err(output)?),
        };
        self.check(held, id, 0o400)?;
        Ok(id)
    }
    pub(in crate::o0) fn check(&self, held: &Retained, id: StageIdentity, mode: u32) -> R<()> {
        if !matches!(mode, 0o400 | 0o500) {
            return Err(output("unexpected Mixed Build stage mode"));
        }
        let identity = || -> R<()> {
            self.check_absent()?;
            let directory = held.directory_file.metadata().map_err(output)?;
            let named_dir = fs::symlink_metadata(held.directory.path()).map_err(output)?;
            let actual = held.file.metadata().map_err(output)?;
            let named = fs::symlink_metadata(Self::stage_path(held)).map_err(output)?;
            let linked_named = fs::symlink_metadata(&held.path).map_err(output)?;
            if !directory.is_dir()
                || !named_dir.is_dir()
                || !id.directory.same_dir(Identity::of(&directory))
                || !id.directory.same_dir(Identity::of(&named_dir))
                || id.directory.uid != self.root.id.uid
                || id.directory.dev != self.root.id.dev
                || id.directory.mode & 0o7777 != 0o700
                || held.directory.path().parent() != Some(self.root.anchor().as_path())
                || !held
                    .directory
                    .path()
                    .file_name()
                    .is_some_and(|s| s.to_string_lossy().starts_with(PREFIX))
                || !actual.is_file()
                || !named.is_file()
                || !linked_named.is_file()
                || Identity::of(&actual) != id.image.at_mode(mode)
                || Identity::of(&named) != Identity::of(&actual)
                || Identity::of(&linked_named) != Identity::of(&actual)
                || id.image.uid != id.directory.uid
                || id.image.dev != id.directory.dev
                || id.image.links != 1
                || id.image.len != held.bytes.len() as u64
                || id.image.len == 0
                || id.image.len > IMAGE_LIMIT
            {
                return Err(output(
                    "Mixed Build stage owner/identity/mode/extent differs",
                ));
            }
            let inventory = fs::read_dir(descriptor(&held.directory_file))
                .map_err(output)?
                .map(|e| e.map(|e| e.file_name()).map_err(output))
                .collect::<R<BTreeSet<_>>>()?;
            if inventory != [std::ffi::OsString::from(PROGRAM)].into() {
                return Err(output("Mixed Build private stage inventory differs"));
            }
            Ok(())
        };
        identity()?;
        let mut readback = vec![0; held.bytes.len()];
        held.file.read_exact_at(&mut readback, 0).map_err(output)?;
        if readback != held.bytes {
            return Err(output("Mixed Build original held bytes differ"));
        }
        identity()
    }
    // Only the private single Mixed candidate calls these after its original
    // model evidence is matched. No staged generic data is accepted here.
    pub(in crate::o0) fn promote(
        &self,
        held: &Retained,
        id: StageIdentity,
        permit: StagePermit<'_, '_>,
    ) -> R<()> {
        if !permit.matches(self, held, id, 0o400) {
            return Err(output("original Mixed Build promotion authority differs"));
        }
        self.check(held, id, 0o400)?;
        held.file
            .set_permissions(fs::Permissions::from_mode(0o500))
            .map_err(output)?;
        self.check(held, id, 0o500)
    }
    pub(in crate::o0) fn install(
        &self,
        held: &Retained,
        id: StageIdentity,
        permit: StagePermit<'_, '_>,
    ) -> R<()> {
        if !permit.matches(self, held, id, 0o500) {
            return Err(output(
                "original Mixed Build installation authority differs",
            ));
        }
        self.check(held, id, 0o500)?;
        // Same private dir FD and exact independently verified regular name.
        // link(2) is atomic no-clobber; no same-uid hostile race guarantee.
        fs::hard_link(Self::stage_path(held), &self.output)
            .map_err(|why| output(format!("atomic no-clobber Mixed Build: {why}")))
    }
}

#[cfg(test)]
impl Destination<'_> {
    // Fixed fixture-only operations in the caller-owned temporary directory.
    // Exercise the actual compiler-created original inode, not raw code.
    pub(in crate::o0) fn exercise_stage_controls(
        &self,
        held: &Retained,
        id: StageIdentity,
    ) -> R<(u64, u64)> {
        use std::{io::Write, os::unix::fs::symlink};
        self.check(held, id, 0o400)?;
        let path = Self::stage_path(held);
        let alias = self.root.anchor().join("fixture-alias");
        fs::hard_link(&path, &alias).map_err(output)?;
        assert!(self.check(held, id, 0o400).is_err());
        fs::remove_file(alias).map_err(output)?;
        let extra = descriptor(&held.directory_file).join("fixture-extra");
        OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&extra)
            .map_err(output)?;
        assert!(self.check(held, id, 0o400).is_err());
        fs::remove_file(extra).map_err(output)?;
        held.file
            .set_permissions(fs::Permissions::from_mode(0o600))
            .map_err(output)?;
        assert!(self.check(held, id, 0o400).is_err());
        let writable = OpenOptions::new()
            .write(true)
            .custom_flags(NOFOLLOW)
            .open(&path)
            .map_err(output)?;
        writable
            .write_all_at(&[held.bytes[0] ^ 1], 0)
            .map_err(output)?;
        held.file
            .set_permissions(fs::Permissions::from_mode(0o400))
            .map_err(output)?;
        assert!(self.check(held, id, 0o400).is_err());
        held.file
            .set_permissions(fs::Permissions::from_mode(0o600))
            .map_err(output)?;
        writable.write_all_at(&held.bytes[..1], 0).map_err(output)?;
        writable
            .set_len(held.bytes.len() as u64 + 1)
            .map_err(output)?;
        held.file
            .set_permissions(fs::Permissions::from_mode(0o400))
            .map_err(output)?;
        assert!(self.check(held, id, 0o400).is_err());
        held.file
            .set_permissions(fs::Permissions::from_mode(0o600))
            .map_err(output)?;
        writable.set_len(held.bytes.len() as u64).map_err(output)?;
        held.file
            .set_permissions(fs::Permissions::from_mode(0o400))
            .map_err(output)?;
        drop(writable);
        self.check(held, id, 0o400)?;
        let displaced = descriptor(&held.directory_file).join("fixture-displaced");
        fs::rename(&path, &displaced).map_err(output)?;
        let mut replacement = OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o600)
            .custom_flags(NOFOLLOW)
            .open(&path)
            .map_err(output)?;
        replacement.write_all(&held.bytes).map_err(output)?;
        replacement
            .set_permissions(fs::Permissions::from_mode(0o400))
            .map_err(output)?;
        drop(replacement);
        assert!(self.check(held, id, 0o400).is_err());
        fs::remove_file(&path).map_err(output)?;
        symlink("fixture-displaced", &path).map_err(output)?;
        assert!(self.check(held, id, 0o400).is_err());
        fs::remove_file(&path).map_err(output)?;
        fs::rename(&displaced, &path).map_err(output)?;
        let mut late = OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&self.output)
            .map_err(output)?;
        late.write_all(b"late fixture").map_err(output)?;
        drop(late);
        assert!(self.check(held, id, 0o400).is_err());
        assert_eq!(fs::read(&self.output).map_err(output)?, b"late fixture");
        fs::remove_file(&self.output).map_err(output)?;
        self.check(held, id, 0o400)?;
        Ok((id.image.dev, id.image.ino))
    }
}
