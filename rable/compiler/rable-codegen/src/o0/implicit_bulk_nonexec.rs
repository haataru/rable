//! Explicit read-only data capture for one completed proof-bound bulk
//! model observation. Never a native admission or executable publication.
use super::super::{Identity, R, err, io};
use super::OwnBulkStreamLinkedModel;
use rable_logic::VerifiedBulkStreamLoop;
use rable_semantics::{bulk_stream_reference::BulkResponse, byte_vec::ReserveOutcome};
use std::{
    collections::BTreeSet,
    fs::{self, File, OpenOptions},
    io::Write,
    os::{
        fd::AsRawFd,
        unix::fs::{FileExt, OpenOptionsExt, PermissionsExt},
    },
    path::{Component, Path, PathBuf},
};
const DIRECTORY_NOFOLLOW: i32 = 0o200000 | 0o400000;
const NOFOLLOW: i32 = 0o400000;
const MAX_IMAGE: u64 = 16 * 1024 * 1024;

fn uid() -> R<u32> {
    let status = fs::read_to_string("/proc/self/status").map_err(io)?;
    let fields = status
        .lines()
        .find_map(|line| line.strip_prefix("Uid:"))
        .ok_or_else(|| err("bulk capture uid record missing"))?
        .split_whitespace()
        .map(str::parse::<u32>)
        .collect::<Result<Vec<_>, _>>()
        .map_err(|why| err(&why.to_string()))?;
    match fields.as_slice() {
        [_, effective, _, filesystem] if effective == filesystem => Ok(*effective),
        _ => Err(err("bulk capture effective/filesystem owner differs")),
    }
}

fn fd_path(file: &File) -> PathBuf {
    PathBuf::from(format!("/proc/self/fd/{}", file.as_raw_fd()))
}
fn same_directory(a: Identity, b: Identity) -> bool {
    (a.dev, a.ino, a.uid, a.mode) == (b.dev, b.ino, b.uid, b.mode)
}
fn absent(path: &Path) -> R<()> {
    match fs::symlink_metadata(path) {
        Ok(_) => Err(err("bulk capture destination already exists")),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(e) => Err(io(e)),
    }
}

/// A capability for an existing canonical absolute private Linux output
/// directory, owned by effective/filesystem uid and exact mode 0700. All
/// publication names are held-FD-relative. This does not defend against
/// hostile same-uid or privileged actors, or hostile mounts.
pub struct OwnBulkStreamOutputDirectory {
    named: PathBuf,
    held: File,
    id: Identity,
}
impl OwnBulkStreamOutputDirectory {
    pub fn open_private(path: &Path) -> R<Self> {
        if !path.is_absolute() || fs::canonicalize(path).map_err(io)? != path {
            return Err(err("bulk capture requires canonical absolute directory"));
        }
        let held = OpenOptions::new()
            .read(true)
            .custom_flags(DIRECTORY_NOFOLLOW)
            .open(path)
            .map_err(io)?;
        let this = Self {
            named: path.to_owned(),
            id: Identity::of(&held.metadata().map_err(io)?),
            held,
        };
        this.check()?;
        Ok(this)
    }

    fn anchor(&self) -> PathBuf {
        fd_path(&self.held)
    }

    fn check(&self) -> R<()> {
        let held = self.held.metadata().map_err(io)?;
        let named = fs::symlink_metadata(&self.named).map_err(io)?;
        let anchor = fs::metadata(self.anchor()).map_err(io)?;
        if !held.is_dir()
            || !named.is_dir()
            || !anchor.is_dir()
            || !same_directory(self.id, Identity::of(&held))
            || !same_directory(self.id, Identity::of(&named))
            || !same_directory(self.id, Identity::of(&anchor))
            || self.id.uid != uid()?
            || self.id.mode & 0o7777 != 0o700
            || fs::canonicalize(&self.named).map_err(io)? != self.named
        {
            return Err(err(
                "bulk capture directory identity, owner or mode differs",
            ));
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
            || leaf.contains('\\')
            || leaf.contains('\0')
        {
            return Err(err("bulk capture requires one leaf"));
        }
        let path = self.anchor().join(leaf);
        absent(&path)?;
        Ok(path)
    }
}

/// Only private typed artifact code can construct this stage. Reads and
/// links use held directory FDs, even if an ancestor is renamed.
struct Staged<'a> {
    root: &'a OwnBulkStreamOutputDirectory,
    image: &'a [u8],
    destination: PathBuf,
    temporary: tempfile::TempDir,
    directory: File,
    directory_id: Identity,
    file: File,
    image_id: Identity,
}

impl<'a> Staged<'a> {
    fn prepare(root: &'a OwnBulkStreamOutputDirectory, image: &'a [u8], leaf: &str) -> R<Self> {
        if image.is_empty() || image.len() as u64 > MAX_IMAGE {
            return Err(err("bulk capture image extent differs"));
        }
        let destination = root.destination(leaf)?;
        let temporary = tempfile::Builder::new()
            .prefix(".rable-bulk-data-")
            .permissions(fs::Permissions::from_mode(0o700))
            .tempdir_in(root.anchor())
            .map_err(io)?;
        let directory = OpenOptions::new()
            .read(true)
            .custom_flags(DIRECTORY_NOFOLLOW)
            .open(temporary.path())
            .map_err(io)?;
        let path = fd_path(&directory).join("image");
        let mut file = OpenOptions::new()
            .read(true)
            .write(true)
            .create_new(true)
            .mode(0o600)
            .custom_flags(NOFOLLOW)
            .open(&path)
            .map_err(io)?;
        file.write_all(image)
            .and_then(|_| file.flush())
            .map_err(io)?;
        // Final file mode has no write or execute permission, regardless
        // of umask. The held descriptor is used only for readback afterwards.
        file.set_permissions(fs::Permissions::from_mode(0o400))
            .map_err(io)?;
        file.sync_all().map_err(io)?;
        let directory_id = Identity::of(&directory.metadata().map_err(io)?);
        let image_id = Identity::of(&file.metadata().map_err(io)?);
        let this = Self {
            root,
            image,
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
        fd_path(&self.directory).join("image")
    }
    fn check_identity(&self) -> R<()> {
        self.root.check()?;
        let dir = self.directory.metadata().map_err(io)?;
        let named_dir = fs::symlink_metadata(self.temporary.path()).map_err(io)?;
        let held = self.file.metadata().map_err(io)?;
        let named = fs::symlink_metadata(self.path()).map_err(io)?;
        if !dir.is_dir()
            || !named_dir.is_dir()
            || Identity::of(&dir) != self.directory_id
            || Identity::of(&named_dir) != self.directory_id
            || self.directory_id.mode & 0o7777 != 0o700
            || self.directory_id.uid != self.root.id.uid
            || self.directory_id.dev != self.root.id.dev
            || self.temporary.path().parent() != Some(self.root.anchor().as_path())
            || self.destination.parent() != Some(self.root.anchor().as_path())
            || !held.is_file()
            || !named.is_file()
            || Identity::of(&held) != self.image_id
            || Identity::of(&named) != self.image_id
            || self.image_id.links != 1
            || self.image_id.mode & 0o7777 != 0o400
            || self.image_id.uid != self.directory_id.uid
            || self.image_id.dev != self.directory_id.dev
            || self.image_id.len != self.image.len() as u64
        {
            return Err(err("bulk capture stage identity, mode or extent differs"));
        }
        let inventory = fs::read_dir(fd_path(&self.directory))
            .map_err(io)?
            .map(|entry| entry.map(|e| e.file_name()).map_err(io))
            .collect::<R<BTreeSet<_>>>()?;
        if inventory != [std::ffi::OsString::from("image")].into() {
            return Err(err("bulk capture stage inventory differs"));
        }
        absent(&self.destination)
    }
    fn check(&self) -> R<()> {
        self.check_identity()?;
        let mut bytes = vec![0; self.image.len()];
        self.file.read_exact_at(&mut bytes, 0).map_err(io)?;
        if bytes != self.image {
            return Err(err("bulk capture exact staged readback differs"));
        }
        self.check_identity()
    }
    fn install(self, replay: impl FnOnce() -> R<()>) -> R<()> {
        self.check()?;
        replay()?;
        self.check()?;
        // Final fallible step is an atomic no-clobber hard link. Drop unlinks
        // only the private stage, never a caller's output on failure.
        fs::hard_link(self.path(), &self.destination).map_err(io)
    }
}

impl OwnBulkStreamLinkedModel<'_> {
    /// Capture the exact already-modeled completed image as a new mode0400
    /// data file. Full source and actual decoded replay occurs before and
    /// immediately prior to installation. This is intentionally not an
    /// executable or Build-equivalent operation.
    pub fn publish_nonexecuting(
        &self,
        proof: &VerifiedBulkStreamLoop,
        reserve: ReserveOutcome,
        reads: &[BulkResponse<'_>],
        output: &OwnBulkStreamOutputDirectory,
        leaf: &str,
    ) -> R<()> {
        self.replay_original(proof, reserve, reads)?;
        let image = self
            .modeled_complete_image()
            .ok_or_else(|| err("bulk capture requires a completed model"))?;
        Staged::prepare(output, image, leaf)?
            .install(|| self.replay_original(proof, reserve, reads))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn private_bulk_capture_stage_rejects_tamper_and_late_destination() {
        let temp = tempfile::Builder::new()
            .permissions(fs::Permissions::from_mode(0o700))
            .tempdir()
            .unwrap();
        let root = temp.path().canonicalize().unwrap();
        let output = OwnBulkStreamOutputDirectory::open_private(&root).unwrap();
        // This is a private filesystem invariant exercise, not a bulk
        // machine or source observation from caller-provided bytes.
        let bytes = b"private-stage-check";
        let stage = Staged::prepare(&output, bytes, "out").unwrap();
        let path = stage.path();
        let extra = root.join("alias");
        fs::hard_link(&path, &extra).unwrap();
        assert!(stage.install(|| Ok(())).is_err());
        assert!(!root.join("out").exists());
        fs::remove_file(extra).unwrap();

        let stage = Staged::prepare(&output, bytes, "out").unwrap();
        let writer = stage.file.try_clone().unwrap();
        assert!(
            stage
                .install(|| { writer.write_all_at(b"X", 0).map_err(io) })
                .is_err()
        );
        assert!(!root.join("out").exists());

        let stage = Staged::prepare(&output, bytes, "out").unwrap();
        assert!(
            stage
                .install(|| { fs::write(root.join("out"), b"keep").map_err(io) })
                .is_err()
        );
        assert_eq!(fs::read(root.join("out")).unwrap(), b"keep");
        assert_eq!(fs::read_dir(root).unwrap().count(), 1);
    }
}
