use super::*;
use std::{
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

#[derive(Clone, Copy, Eq, PartialEq)]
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
    err(&format!("nonexecuting original byte output: {e}"))
}

// Restrict the capability to a directory owned by the actual effective
// and filesystem user. Linux's kernel-generated uid record is used here
// rather than trusting an environment variable or the directory owner alone.
fn checked_uid() -> R<u32> {
    let status = fs::read_to_string("/proc/self/status").map_err(io_error)?;
    let raw = status
        .lines()
        .find_map(|line| line.strip_prefix("Uid:"))
        .ok_or_else(|| err("nonexecuting output uid record absent"))?;
    let ids = raw
        .split_whitespace()
        .map(str::parse::<u32>)
        .collect::<Result<Vec<_>, _>>()
        .map_err(|_| err("nonexecuting output uid record malformed"))?;
    match ids.as_slice() {
        [_, effective, _, filesystem] if effective == filesystem => Ok(*effective),
        _ => Err(err(
            "nonexecuting output effective/filesystem owner differs",
        )),
    }
}

fn fd_path(file: &File) -> PathBuf {
    PathBuf::from(format!("/proc/self/fd/{}", file.as_raw_fd()))
}

/// A narrowly scoped Linux output directory capability. Opens only an
/// existing, canonical absolute directory, owned by this process's
/// effective/filesystem uid with exact private mode 0700. All writes are
/// restricted to a caller-selected single new leaf under the held directory.
///
/// The capability addresses the held directory inode, not an arbitrary
/// pathname. Its current named identity is checked before staging and
/// installation. It is not a defense against a concurrent actor with the
/// same uid, a privileged actor, or hostile mounts; if an ancestor is
/// renamed concurrently after the final check, operations remain anchored
/// to the held directory, not a replacement directory at the old name.
pub struct OwnO0ByteOutputDirectory {
    named: PathBuf,
    held: File,
    id: Id,
}
impl OwnO0ByteOutputDirectory {
    pub fn open_private(path: &Path) -> R<Self> {
        if !path.is_absolute() || fs::canonicalize(path).map_err(io_error)? != path {
            return Err(err(
                "nonexecuting output requires canonical absolute directory",
            ));
        }
        let held = OpenOptions::new()
            .read(true)
            .custom_flags(DIRECTORY_NOFOLLOW)
            .open(path)
            .map_err(io_error)?;
        let result = Self {
            named: path.to_owned(),
            id: Id::of(&held.metadata().map_err(io_error)?),
            held,
        };
        result.check()?;
        Ok(result)
    }
    fn anchor(&self) -> PathBuf {
        fd_path(&self.held)
    }
    fn check(&self) -> R<()> {
        let held = self.held.metadata().map_err(io_error)?;
        let named = fs::symlink_metadata(&self.named).map_err(io_error)?;
        let anchor = fs::metadata(self.anchor()).map_err(io_error)?;
        if !held.is_dir()
            || !named.is_dir()
            || !anchor.is_dir()
            || !self.id.directory_matches(Id::of(&held))
            || !self.id.directory_matches(Id::of(&named))
            || !self.id.directory_matches(Id::of(&anchor))
            || self.id.uid != checked_uid()?
            || self.id.mode & 0o7777 != 0o700
            || fs::canonicalize(&self.named).map_err(io_error)? != self.named
        {
            return Err(err(
                "nonexecuting output private directory identity/owner/mode differs",
            ));
        }
        Ok(())
    }
    fn leaf(&self, leaf: &str) -> R<PathBuf> {
        self.check()?;
        let mut components = Path::new(leaf).components();
        if !matches!(
            (components.next(), components.next()),
            (Some(Component::Normal(_)), None)
        ) || leaf.contains('/')
            || leaf.contains('\0')
        {
            return Err(err(
                "nonexecuting output requires a single destination leaf",
            ));
        }
        Ok(self.anchor().join(leaf))
    }
}

// Only the data route exists without the separately opted-in Build feature.
// Permission transitions are private, never supplied by a caller.
#[derive(Clone, Copy)]
enum StagedMode {
    Data,
    #[cfg(any(
        feature = "own-o0-original-byte-build",
        feature = "own-o0-original-file-build",
        feature = "own-o0-original-file-combined-build"
    ))]
    BuildReadOnly,
    #[cfg(any(
        feature = "own-o0-original-byte-build",
        feature = "own-o0-original-file-build",
        feature = "own-o0-original-file-combined-build"
    ))]
    BuildExecutable,
}
impl StagedMode {
    fn permissions(self) -> u32 {
        match self {
            Self::Data => 0o600,
            #[cfg(any(
                feature = "own-o0-original-byte-build",
                feature = "own-o0-original-file-build",
                feature = "own-o0-original-file-combined-build"
            ))]
            Self::BuildReadOnly => 0o400,
            #[cfg(any(
                feature = "own-o0-original-byte-build",
                feature = "own-o0-original-file-build",
                feature = "own-o0-original-file-combined-build"
            ))]
            Self::BuildExecutable => 0o500,
        }
    }
}

struct StageFiles<'a> {
    bytes: &'a [u8],
    root: &'a OwnO0ByteOutputDirectory,
    destination: PathBuf,
    temporary: tempfile::TempDir,
    directory: File,
    directory_id: Id,
    file: File,
    image_id: Id,
}

impl<'a> StageFiles<'a> {
    fn prepare(bytes: &'a [u8], root: &'a OwnO0ByteOutputDirectory, leaf: &str) -> R<Self> {
        let destination = root.leaf(leaf)?;
        let temporary = tempfile::Builder::new()
            .prefix(".rable-byte-nonexec-")
            .permissions(fs::Permissions::from_mode(0o700))
            .tempdir_in(root.anchor())
            .map_err(io_error)?;
        fs::set_permissions(temporary.path(), fs::Permissions::from_mode(0o700))
            .map_err(io_error)?;
        let directory = OpenOptions::new()
            .read(true)
            .custom_flags(DIRECTORY_NOFOLLOW)
            .open(temporary.path())
            .map_err(io_error)?;
        let path = fd_path(&directory).join("program");
        let mut file = OpenOptions::new()
            .read(true)
            .write(true)
            .create_new(true)
            .mode(0o600)
            .custom_flags(NOFOLLOW)
            .open(&path)
            .map_err(io_error)?;
        file.write_all(bytes)
            .and_then(|_| file.flush())
            .map_err(io_error)?;
        file.set_permissions(fs::Permissions::from_mode(0o600))
            .map_err(io_error)?;
        let directory_id = Id::of(&directory.metadata().map_err(io_error)?);
        let image_id = Id::of(&file.metadata().map_err(io_error)?);
        Ok(Self {
            bytes,
            root,
            destination,
            temporary,
            directory,
            directory_id,
            file,
            image_id,
        })
    }
    fn path(&self) -> PathBuf {
        fd_path(&self.directory).join("program")
    }
    fn check_identity(&self, mode: StagedMode) -> R<()> {
        let expected = Id {
            mode: (self.image_id.mode & !0o7777) | mode.permissions(),
            ..self.image_id
        };
        self.root.check()?;
        let directory = self.directory.metadata().map_err(io_error)?;
        let named_dir = fs::symlink_metadata(self.temporary.path()).map_err(io_error)?;
        let held = self.file.metadata().map_err(io_error)?;
        let named = fs::symlink_metadata(self.path()).map_err(io_error)?;
        if !directory.is_dir()
            || !named_dir.is_dir()
            || Id::of(&directory) != self.directory_id
            || Id::of(&named_dir) != self.directory_id
            || self.directory_id.mode & 0o7777 != 0o700
            || self.directory_id.uid != self.root.id.uid
            || self.directory_id.dev != self.root.id.dev
            || self.temporary.path().parent() != Some(self.root.anchor().as_path())
            || self.destination.parent() != Some(self.root.anchor().as_path())
            || !held.is_file()
            || !named.is_file()
            || Id::of(&held) != expected
            || Id::of(&named) != expected
            || self.image_id.uid != self.directory_id.uid
            || self.image_id.dev != self.directory_id.dev
            || self.image_id.mode & 0o7777 != 0o600
            || self.image_id.links != 1
            || self.image_id.len != self.bytes.len() as u64
        {
            return Err(err(
                "nonexecuting original byte staged identity/extent/mode differs",
            ));
        }
        let inventory = fs::read_dir(fd_path(&self.directory))
            .map_err(io_error)?
            .map(|e| e.map(|e| e.file_name()).map_err(io_error))
            .collect::<R<BTreeSet<_>>>()?;
        if inventory != [std::ffi::OsString::from("program")].into() {
            return Err(err("nonexecuting original byte stage inventory differs"));
        }
        Ok(())
    }
    fn check(&self, mode: StagedMode) -> R<()> {
        self.check_identity(mode)?;
        let mut bytes = vec![0; self.bytes.len()];
        self.file.read_exact_at(&mut bytes, 0).map_err(io_error)?;
        if bytes != self.bytes {
            return Err(err("nonexecuting original byte staged readback differs"));
        }
        self.check_identity(mode)
    }
}

// Preserve the private ByteBuffer artifact/proof binding on top of the
// shared held filesystem stage. Only this wrapper can reach its existing
// executable transitions, and only under that separate Build feature.
struct Staged<'a, 'p> {
    artifact: &'a Artifact<'p>,
    files: StageFiles<'a>,
}
impl<'a, 'p> std::ops::Deref for Staged<'a, 'p> {
    type Target = StageFiles<'a>;
    fn deref(&self) -> &Self::Target {
        &self.files
    }
}
impl<'a, 'p> Staged<'a, 'p> {
    fn prepare(
        artifact: &'a Artifact<'p>,
        proof: &VerifiedByteBuffer,
        root: &'a OwnO0ByteOutputDirectory,
        leaf: &str,
    ) -> R<Self> {
        // Original exact finite admitted proof, support/loader/caller and
        // source/CPU/policy replay before any output stage is created.
        artifact.replay(proof)?;
        let staged = Self {
            artifact,
            files: StageFiles::prepare(&artifact.image, root, leaf)?,
        };
        staged.check()?;
        Ok(staged)
    }
    fn check(&self) -> R<()> {
        self.check_mode(StagedMode::Data)
    }
    fn check_mode(&self, mode: StagedMode) -> R<()> {
        self.artifact.seals()?;
        self.files.check(mode)
    }
    fn install(self, artifact: &Artifact<'_>, proof: &VerifiedByteBuffer) -> R<()> {
        if !std::ptr::eq(self.artifact, artifact) || !std::ptr::eq(artifact.proof, proof) {
            return Err(err("nonexecuting output detached artifact/proof"));
        }
        self.check()?;
        artifact.replay(proof)?;
        self.check()?;
        fs::hard_link(self.path(), &self.destination)
            .map_err(|e| err(&format!("nonexecuting original byte cannot publish: {e}")))?;
        // Atomic no-clobber installation is the final fallible operation.
        // Dropping the private same-parent stage removes its own name.
        Ok(())
    }
}
// Direct FilePrefix consumes only the existing typed, exact linked
// artifact. No byte/callback publisher, permission transition or native
// readiness token: the finite corpus remains evidence for this data only.
#[cfg(feature = "own-o0-prefix-nonexec-publication")]
impl OwnO0ByteOutputDirectory {
    pub(crate) fn publish_prefix_data(
        &self,
        artifact: &crate::OwnO0FilePrefixLinkedArtifact<'_>,
        proof: &rable_logic::file_prefix_composite::VerifiedFilePrefixComposite,
        leaf: &str,
    ) -> R<()> {
        artifact
            .check_binding(proof)
            .map_err(|why| why.to_string())?;
        let files = StageFiles::prepare(artifact.bytes(), self, leaf)?;
        files.check(StagedMode::Data)?;
        artifact
            .check_binding(proof)
            .map_err(|why| why.to_string())?;
        if !std::ptr::eq(files.bytes, artifact.bytes()) {
            return Err(err("nonexecuting original FilePrefix detached stage data"));
        }
        files.check(StagedMode::Data)?;
        fs::hard_link(files.path(), &files.destination).map_err(|why| {
            err(&format!(
                "nonexecuting original FilePrefix cannot publish: {why}"
            ))
        })?;
        Ok(())
    }
}

// Crate-internal data-only seam for the exact typed original FileBuffer
// adapter. It cannot change mode, select another result or return a raw
// stage. Each caller must rebind the same sealed image and its own exact
// original proof/policy before creation and immediately before installation.
#[cfg(feature = "own-o0-original-file-nonexec-publication")]
pub(crate) fn publish_selected_file_data(
    bytes: &[u8],
    root: &OwnO0ByteOutputDirectory,
    leaf: &str,
    replay_binding: impl Fn() -> R<()>,
) -> R<()> {
    replay_binding()?;
    let stage = StageFiles::prepare(bytes, root, leaf)?;
    stage.check(StagedMode::Data)?;
    replay_binding()?;
    stage.check(StagedMode::Data)?;
    fs::hard_link(stage.path(), &stage.destination).map_err(|why| {
        err(&format!(
            "nonexecuting original FileBuffer cannot publish: {why}"
        ))
    })?;
    Ok(())
}

// Separate typed File Build consumer. No generic executable bytes/callback
// seam: only the privately constructed original all-policy payload can
// enter. Existing Byte and selected File data stages remain unchanged.
#[cfg(any(
    feature = "own-o0-original-file-build",
    feature = "own-o0-original-file-combined-build"
))]
mod restricted_file_build {
    use super::*;
    use crate::o0::implicit_file_owner_threshold_link::FileBuildPayload;

    struct FileStage<'a, 'p> {
        payload: FileBuildPayload<'a, 'p>,
        files: StageFiles<'a>,
    }
    // The filesystem stage validates its own held inode and expected bytes.
    // That is not by itself the original File proof/CPU authority. Keep
    // both borrowed capabilities bound to the same captured slice, even
    // when an independently staged file happens to contain identical data.
    fn check_bound_file(
        payload: &FileBuildPayload<'_, '_>,
        files: &StageFiles<'_>,
        mode: StagedMode,
    ) -> R<()> {
        if !std::ptr::eq(payload.image, files.bytes) {
            return Err(err("restricted original File Build detached stage image"));
        }
        files.check(mode)
    }

    impl<'a, 'p> FileStage<'a, 'p> {
        fn prepare(
            payload: FileBuildPayload<'a, 'p>,
            root: &'a OwnO0ByteOutputDirectory,
            leaf: &str,
        ) -> R<Self> {
            payload.replay()?;
            let files = StageFiles::prepare(payload.image, root, leaf)?;
            check_bound_file(&payload, &files, StagedMode::Data)?;
            Ok(Self { payload, files })
        }
        fn seal_read_only(&self) -> R<()> {
            check_bound_file(&self.payload, &self.files, StagedMode::Data)?;
            self.files
                .file
                .set_permissions(fs::Permissions::from_mode(0o400))
                .map_err(io_error)?;
            check_bound_file(&self.payload, &self.files, StagedMode::BuildReadOnly)
        }
        fn make_executable(self) -> R<ExecutableFileStage<'a, 'p>> {
            check_bound_file(&self.payload, &self.files, StagedMode::BuildReadOnly)?;
            self.payload.replay()?;
            check_bound_file(&self.payload, &self.files, StagedMode::BuildReadOnly)?;
            self.files
                .file
                .set_permissions(fs::Permissions::from_mode(0o500))
                .map_err(io_error)?;
            check_bound_file(&self.payload, &self.files, StagedMode::BuildExecutable)?;
            Ok(ExecutableFileStage {
                payload: self.payload,
                files: self.files,
            })
        }
    }

    struct ExecutableFileStage<'a, 'p> {
        payload: FileBuildPayload<'a, 'p>,
        files: StageFiles<'a>,
    }
    impl ExecutableFileStage<'_, '_> {
        fn install(self) -> R<()> {
            // Permission transition never transfers authority to raw bytes.
            // Revalidate the exact source proof and original machine data
            // while holding the same stage, then check the held readback
            // again immediately before the final no-clobber installation.
            check_bound_file(&self.payload, &self.files, StagedMode::BuildExecutable)?;
            self.payload.replay()?;
            check_bound_file(&self.payload, &self.files, StagedMode::BuildExecutable)?;
            fs::hard_link(self.files.path(), &self.files.destination).map_err(|why| {
                err(&format!(
                    "restricted original File Build cannot publish: {why}"
                ))
            })?;
            Ok(())
        }
    }

    pub(crate) fn publish_restricted_file_build(
        payload: FileBuildPayload<'_, '_>,
        root: &OwnO0ByteOutputDirectory,
        leaf: &str,
    ) -> R<()> {
        let stage = FileStage::prepare(payload, root, leaf)?;
        stage.seal_read_only()?;
        stage.make_executable()?.install()
    }

    #[cfg(feature = "own-o0-original-file-combined-build")]
    #[test]
    fn original_combined_file_build_same_bytes_wrong_inode_and_install_no_launch() {
        let text = include_str!("../../../rable-mir/tests/fixtures/byte-buffer/file-read.rb").replace("\r\n","\n")
            .replace("result == 7 }", "result == 7 || result == 8 }")
            .replace("vec_drop(bytes);\n            if closed { return status; } else { return 7; }",
                "let valid: bool = vec_utf8_valid(&bytes); let data: bool = status == 0; vec_drop(bytes); if closed { if data { if valid { return 0; } else { return 8; } } return status; } else { return 7; }");
        let (f, returns) =
            rable_mir::byte_buffer::lower_source_file(&rable_syntax::parse(&text).unwrap())
                .unwrap();
        let proof = rable_logic::verify_byte_buffer_file(&f, &returns).unwrap();
        let built = crate::prepare_own_original_combined_file_build(&proof).unwrap();
        let tmp = tempfile::tempdir().unwrap();
        fs::set_permissions(tmp.path(), fs::Permissions::from_mode(0o700)).unwrap();
        let root = OwnO0ByteOutputDirectory::open_private(tmp.path()).unwrap();
        let stage = FileStage::prepare(built.test_payload(&proof), &root, "out").unwrap();
        stage.seal_read_only().unwrap();
        let path = stage.files.path();
        let parked = path.with_file_name("parked");
        fs::rename(&path, &parked).unwrap();
        fs::write(&path, built.test_payload(&proof).image).unwrap();
        fs::set_permissions(&path, fs::Permissions::from_mode(0o400)).unwrap();
        assert_eq!(
            fs::read(&path).unwrap().as_slice(),
            built.test_payload(&proof).image
        );
        assert!(stage.make_executable().is_err());
        assert_eq!(fs::read_dir(tmp.path()).unwrap().count(), 0);

        let copied = built.test_payload(&proof).image.to_vec();
        let stage = FileStage::prepare(built.test_payload(&proof), &root, "copied").unwrap();
        stage.seal_read_only().unwrap();
        let mut stage = stage.make_executable().unwrap();
        stage.files.bytes = &copied;
        stage.files.check(StagedMode::BuildExecutable).unwrap();
        assert!(
            stage
                .install()
                .unwrap_err()
                .contains("detached stage image")
        );
        assert!(!tmp.path().join("copied").exists());
        let stage = FileStage::prepare(built.test_payload(&proof), &root, "out").unwrap();
        stage.seal_read_only().unwrap();
        let stage = stage.make_executable().unwrap();
        fs::write(tmp.path().join("out"), b"late").unwrap();
        assert!(stage.install().is_err());
        assert_eq!(fs::read(tmp.path().join("out")).unwrap(), b"late");
        built.publish(&proof, &root, "exact").unwrap();
        assert_eq!(
            fs::read(tmp.path().join("exact")).unwrap().as_slice(),
            built.test_payload(&proof).image
        );
        assert_eq!(
            fs::metadata(tmp.path().join("exact")).unwrap().mode() & 0o7777,
            0o500
        );
        assert_eq!(fs::read_dir(tmp.path()).unwrap().count(), 2);
    }

    #[cfg(feature = "own-o0-original-file-build")]
    #[test]
    fn original_file_restricted_build_stage_transitions_and_mutations_no_launch() {
        use crate::o0::implicit_file_owner_threshold::Case as FileCase;
        let proof = FileCase::Base.proof().unwrap();
        let built = crate::prepare_own_original_file_build(&proof).unwrap();
        let outer = tempfile::tempdir().unwrap();
        let dir = outer.path().join("private");
        let swapped = outer.path().join("swapped");
        fs::create_dir(&dir).unwrap();
        fs::set_permissions(&dir, fs::Permissions::from_mode(0o700)).unwrap();
        let root = OwnO0ByteOutputDirectory::open_private(&dir).unwrap();
        let stage = FileStage::prepare(built.test_payload(&proof), &root, "exact").unwrap();
        assert_eq!(stage.files.image_id.mode & 0o7777, 0o600);
        stage.seal_read_only().unwrap();
        assert_eq!(stage.files.file.metadata().unwrap().mode() & 0o7777, 0o400);
        let stage = stage.make_executable().unwrap();
        assert_eq!(stage.files.file.metadata().unwrap().mode() & 0o7777, 0o500);
        let expected = Id {
            mode: (stage.files.image_id.mode & !0o7777) | 0o500,
            ..stage.files.image_id
        };
        stage.install().unwrap();
        assert!(Id::of(&fs::symlink_metadata(dir.join("exact")).unwrap()) == expected);
        let original = fs::read(dir.join("exact")).unwrap();
        assert_eq!(original, built.test_payload(&proof).image);
        // Wrong image even with exact contents, not the held proof's image.
        let mut detached = built.test_payload(&proof);
        detached.image = &original;
        assert!(FileStage::prepare(detached, &root, "out").is_err());
        // A self-consistent held filesystem stage for an exact byte copy
        // does not inherit the original artifact's typed authority.
        let copied = StageFiles::prepare(&original, &root, "copied").unwrap();
        copied.check(StagedMode::Data).unwrap();
        let mismatched = FileStage {
            payload: built.test_payload(&proof),
            files: copied,
        };
        assert!(
            mismatched
                .seal_read_only()
                .unwrap_err()
                .contains("detached stage image")
        );
        drop(mismatched);
        assert!(!dir.join("copied").exists());
        let stage = FileStage::prepare(built.test_payload(&proof), &root, "copied").unwrap();
        stage.seal_read_only().unwrap();
        let mut executable = stage.make_executable().unwrap();
        executable.files.bytes = &original;
        executable.files.check(StagedMode::BuildExecutable).unwrap();
        assert!(
            executable
                .install()
                .unwrap_err()
                .contains("detached stage image")
        );
        assert!(!dir.join("copied").exists());

        // Replacing the payload alone after mode0500 is likewise rejected,
        // even though all retained file bytes and inode checks still pass.
        let stage = FileStage::prepare(built.test_payload(&proof), &root, "out").unwrap();
        stage.seal_read_only().unwrap();
        let mut executable = stage.make_executable().unwrap();
        executable.payload.image = &original;
        executable.files.check(StagedMode::BuildExecutable).unwrap();
        assert!(
            executable
                .install()
                .unwrap_err()
                .contains("detached stage image")
        );
        assert!(!dir.join("out").exists());
        // The payload can refer to the identical original image, but an
        // equal cloned proof is not the borrowed original proof authority.
        // File readback and pointer binding alone cannot reject this case;
        // the final same-image proof replay must do so.
        let clone = proof.clone();
        let stage = FileStage::prepare(built.test_payload(&proof), &root, "out").unwrap();
        stage.seal_read_only().unwrap();
        let mut executable = stage.make_executable().unwrap();
        executable.payload = built.test_payload(&clone);
        check_bound_file(
            &executable.payload,
            &executable.files,
            StagedMode::BuildExecutable,
        )
        .unwrap();
        assert!(
            executable
                .install()
                .unwrap_err()
                .contains("detached proof/image")
        );
        assert!(!dir.join("out").exists());
        let stage = FileStage::prepare(built.test_payload(&proof), &root, "out").unwrap();
        stage.files.file.write_at(&[original[0] ^ 1], 0).unwrap();
        assert!(stage.seal_read_only().is_err());
        drop(stage);

        let stage = FileStage::prepare(built.test_payload(&proof), &root, "out").unwrap();
        stage.seal_read_only().unwrap();
        stage.files.file.write_at(&[original[0] ^ 1], 0).unwrap();
        assert!(stage.make_executable().is_err());
        let stage = FileStage::prepare(built.test_payload(&proof), &root, "out").unwrap();
        stage.seal_read_only().unwrap();
        let stage = stage.make_executable().unwrap();
        stage
            .files
            .file
            .set_permissions(fs::Permissions::from_mode(0o600))
            .unwrap();
        assert!(stage.install().is_err());
        let stage = FileStage::prepare(built.test_payload(&proof), &root, "out").unwrap();
        stage.seal_read_only().unwrap();
        let stage = stage.make_executable().unwrap();
        fs::hard_link(
            stage.files.path(),
            fd_path(&stage.files.directory).join("alias"),
        )
        .unwrap();
        assert!(stage.install().is_err());
        assert_eq!(fs::read_dir(&dir).unwrap().count(), 1);
        let stage = FileStage::prepare(built.test_payload(&proof), &root, "out").unwrap();
        stage.seal_read_only().unwrap();
        let stage = stage.make_executable().unwrap();
        fs::write(dir.join("out"), b"late").unwrap();
        assert!(stage.install().unwrap_err().contains("cannot publish"));
        assert_eq!(fs::read(dir.join("out")).unwrap(), b"late");
        let stage = FileStage::prepare(built.test_payload(&proof), &root, "new").unwrap();
        stage.seal_read_only().unwrap();
        let stage = stage.make_executable().unwrap();
        fs::rename(&dir, &swapped).unwrap();
        fs::create_dir(&dir).unwrap();
        fs::set_permissions(&dir, fs::Permissions::from_mode(0o700)).unwrap();
        assert!(stage.install().is_err());
        assert_eq!(fs::read_dir(&dir).unwrap().count(), 0);
        assert_eq!(fs::read_dir(&swapped).unwrap().count(), 2);
        assert_eq!(fs::read(swapped.join("exact")).unwrap(), original);
    }
}

#[cfg(any(
    feature = "own-o0-original-file-build",
    feature = "own-o0-original-file-combined-build"
))]
pub(crate) use restricted_file_build::publish_restricted_file_build;
impl OwnO0OriginalByteModelArtifact<'_> {
    /// Install exactly this retained, model-checked image as a new data file
    /// with mode 0600. Replays source and machine model twice without machine
    /// emission, linking, runtime compilation or generated execution. Only
    /// the held private directory and the single new leaf are accepted.
    /// No executable authority, raw bytes or publication path is returned;
    /// existing files, directories and symlinks are never replaced.
    pub fn publish_nonexecuting(
        &self,
        proof: &VerifiedByteBuffer,
        root: &OwnO0ByteOutputDirectory,
        leaf: &str,
    ) -> R<()> {
        Staged::prepare(&self.inner, proof, root, leaf)?.install(&self.inner, proof)
    }
}

#[cfg(test)]
#[test]
fn original_byte_normal_nonexec_private_stage_and_parent_substitution_no_launch() {
    let p = source_proof(&Case::OwningResult.source());
    let other = source_proof(&Case::OwningResult.source().replace("255", "254"));
    let a = Artifact::stage(&p).unwrap();
    let b = Artifact::stage(&other).unwrap();
    let outer = tempfile::tempdir().unwrap();
    let dir = outer.path().join("private");
    let swapped = outer.path().join("swapped");
    fs::create_dir(&dir).unwrap();
    fs::set_permissions(&dir, fs::Permissions::from_mode(0o700)).unwrap();
    let root = OwnO0ByteOutputDirectory::open_private(&dir).unwrap();
    let stage = Staged::prepare(&a, &p, &root, "exact").unwrap();
    let expected = stage.image_id;
    stage.install(&a, &p).unwrap();
    let installed = dir.join("exact");
    assert!(Id::of(&fs::symlink_metadata(&installed).unwrap()) == expected);
    assert_eq!(fs::read(&installed).unwrap(), a.image);
    fs::remove_file(&installed).unwrap();
    let stage = Staged::prepare(&a, &p, &root, "out").unwrap();
    assert!(stage.install(&b, &other).unwrap_err().contains("detached"));
    let stage = Staged::prepare(&a, &p, &root, "out").unwrap();
    stage.file.write_at(&[a.image[0] ^ 1], 0).unwrap();
    assert!(
        stage
            .install(&a, &p)
            .unwrap_err()
            .contains("readback differs")
    );
    assert_eq!(fs::read_dir(&dir).unwrap().count(), 0);
    let stage = Staged::prepare(&a, &p, &root, "out").unwrap();
    stage
        .file
        .set_permissions(fs::Permissions::from_mode(0o400))
        .unwrap();
    assert!(stage.install(&a, &p).is_err());
    let stage = Staged::prepare(&a, &p, &root, "out").unwrap();
    fs::hard_link(stage.path(), fd_path(&stage.directory).join("alias")).unwrap();
    assert!(stage.install(&a, &p).is_err());
    let stage = Staged::prepare(&a, &p, &root, "out").unwrap();
    fs::rename(stage.path(), fd_path(&stage.directory).join("old")).unwrap();
    fs::write(stage.path(), &a.image).unwrap();
    fs::set_permissions(stage.path(), fs::Permissions::from_mode(0o600)).unwrap();
    assert!(stage.install(&a, &p).is_err());
    let stage = Staged::prepare(&a, &p, &root, "out").unwrap();
    fs::write(dir.join("out"), b"late").unwrap();
    assert!(
        stage
            .install(&a, &p)
            .unwrap_err()
            .contains("cannot publish")
    );
    assert_eq!(fs::read(dir.join("out")).unwrap(), b"late");
    let stage = Staged::prepare(&a, &p, &root, "different").unwrap();
    fs::rename(&dir, &swapped).unwrap();
    fs::create_dir(&dir).unwrap();
    fs::set_permissions(&dir, fs::Permissions::from_mode(0o700)).unwrap();
    assert!(stage.install(&a, &p).is_err());
    assert_eq!(fs::read_dir(&dir).unwrap().count(), 0);
    assert_eq!(fs::read_dir(&swapped).unwrap().count(), 1);
    assert_eq!(fs::read(swapped.join("out")).unwrap(), b"late");
    assert!(!swapped.join("different").exists());
    assert!(root.check().is_err());
}

#[cfg(feature = "own-o0-original-byte-build")]
#[path = "implicit_byte_owner_restricted_build.rs"]
mod restricted_build;
#[cfg(feature = "own-o0-original-byte-build")]
pub use restricted_build::{OwnO0OriginalByteBuildArtifact, prepare_own_original_byte_build};
