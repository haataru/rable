// Private implementation of one bounded, nonexecuting publication authority.
// The legacy ordinary Build produces executable output; this is NOT Build parity.
use super::*;
use std::{
    fs::{self, File, Metadata, OpenOptions},
    io::Write,
    os::{
        fd::AsRawFd,
        unix::fs::{FileExt, MetadataExt, OpenOptionsExt, PermissionsExt},
    },
    path::{Component, Path, PathBuf},
};

type PublicationResult<T> = Result<T, String>;
const DIRECTORY_NOFOLLOW: i32 = 0o200000 | 0o400000;
const NOFOLLOW: i32 = 0o400000;
const NONBLOCK: i32 = 0o4000;
const MAX_SOURCE_BYTES: u64 = 16 * 1024 * 1024;
#[derive(Clone, Copy, Eq, PartialEq)]
struct Identity {
    dev: u64,
    ino: u64,
    uid: u32,
    mode: u32,
    links: u64,
    len: u64,
}
impl Identity {
    fn of(m: &Metadata) -> Self {
        Self {
            dev: m.dev(),
            ino: m.ino(),
            uid: m.uid(),
            mode: m.mode(),
            links: m.nlink(),
            len: m.len(),
        }
    }
    fn same_directory(self, b: Self) -> bool {
        (self.dev, self.ino, self.uid, self.mode) == (b.dev, b.ino, b.uid, b.mode)
    }
}
fn io(e: std::io::Error) -> String {
    format!("nominal nonexecuting I/O: {e}")
}
fn current_uid() -> PublicationResult<u32> {
    let status = fs::read_to_string("/proc/self/status").map_err(io)?;
    let row = status
        .lines()
        .find_map(|line| line.strip_prefix("Uid:"))
        .ok_or("nominal uid record absent")?;
    let ids = row
        .split_whitespace()
        .map(str::parse::<u32>)
        .collect::<Result<Vec<_>, _>>()
        .map_err(|_| "nominal uid record malformed")?;
    match ids.as_slice() {
        [_, e, _, f] if e == f => Ok(*e),
        _ => Err("nominal effective/filesystem owner differs".into()),
    }
}
fn fd_path(file: &File) -> PathBuf {
    PathBuf::from(format!("/proc/self/fd/{}", file.as_raw_fd()))
}

/// Held existing private directory for one single-source nominal model.
/// Opens only a canonical absolute directory owned by the effective and
/// filesystem uid, exact mode 0700. Source and destination are single leaves
/// anchored to its FD. This is not a defense against concurrent same-uid or
/// privileged actors, or hostile mounts. A late ancestor rename cannot
/// redirect installation to a replacement at the old name.
pub struct OwnO0NominalOutputDirectory {
    named: PathBuf,
    held: File,
    id: Identity,
}
impl OwnO0NominalOutputDirectory {
    pub fn open_private(path: &Path) -> PublicationResult<Self> {
        if !path.is_absolute() || fs::canonicalize(path).map_err(io)? != path {
            return Err("nominal publication requires canonical absolute directory".into());
        }
        let held = OpenOptions::new()
            .read(true)
            .custom_flags(DIRECTORY_NOFOLLOW)
            .open(path)
            .map_err(io)?;
        let root = Self {
            named: path.to_owned(),
            id: Identity::of(&held.metadata().map_err(io)?),
            held,
        };
        root.check()?;
        Ok(root)
    }
    fn anchor(&self) -> PathBuf {
        fd_path(&self.held)
    }
    fn check(&self) -> PublicationResult<()> {
        let held = self.held.metadata().map_err(io)?;
        let named = fs::symlink_metadata(&self.named).map_err(io)?;
        let anchor = fs::metadata(self.anchor()).map_err(io)?;
        if !held.is_dir()
            || !named.is_dir()
            || !anchor.is_dir()
            || !self.id.same_directory(Identity::of(&held))
            || !self.id.same_directory(Identity::of(&named))
            || !self.id.same_directory(Identity::of(&anchor))
            || self.id.uid != current_uid()?
            || self.id.mode & 0o7777 != 0o700
            || fs::canonicalize(&self.named).map_err(io)? != self.named
        {
            return Err("nominal publication private directory identity/owner/mode differs".into());
        }
        Ok(())
    }
    fn leaf(&self, leaf: &str) -> PublicationResult<PathBuf> {
        self.check()?;
        let mut parts = Path::new(leaf).components();
        if !matches!(
            (parts.next(), parts.next()),
            (Some(Component::Normal(_)), None)
        ) || leaf.contains('/')
            || leaf.contains('\0')
        {
            return Err("nominal publication requires one leaf".into());
        }
        Ok(self.anchor().join(leaf))
    }
}
fn absent(path: &Path) -> PublicationResult<()> {
    match fs::symlink_metadata(path) {
        Ok(_) => Err("nominal publication destination already exists".into()),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(e) => Err(io(e)),
    }
}
fn exact_identity(file: &File, name: &Path, id: Identity) -> PublicationResult<()> {
    let a = file.metadata().map_err(io)?;
    let b = fs::symlink_metadata(name).map_err(io)?;
    if !a.is_file()
        || !b.is_file()
        || Identity::of(&a) != id
        || Identity::of(&b) != id
        || id.links != 1
    {
        return Err("nominal publication file identity/extent/mode differs".into());
    }
    Ok(())
}
fn read_exact(file: &File, len: u64) -> PublicationResult<Vec<u8>> {
    let n = usize::try_from(len)
        .map_err(|_| "nominal publication read extent exceeds address space")?;
    let mut readback = Vec::new();
    readback
        .try_reserve_exact(n)
        .map_err(|_| "nominal publication read allocation refused")?;
    readback.resize(n, 0);
    file.read_exact_at(&mut readback, 0).map_err(io)?;
    Ok(readback)
}
fn original_entry(proof: &VerifiedProgram) -> PublicationResult<()> {
    let f = proof
        .program()
        .functions
        .iter()
        .find(|f| f.name == "main")
        .ok_or("native entry requires fn main()")?;
    if !f.params.is_empty() {
        return Err("native main must have no parameters".into());
    }
    if !f.ret.is_integer() && !matches!(f.ret, Ty::Bool | Ty::Unit) {
        return Err("native main must return a fixed-width integer, bool, or ()".into());
    }
    if !f
        .requires
        .iter()
        .all(|e| matches!(e.kind, ExprKind::Bool(true)))
    {
        return Err("native main has no caller: omit requires or use literal true".into());
    }
    Ok(())
}
struct SourceSeal {
    name: PathBuf,
    file: File,
    id: Identity,
    bytes: Vec<u8>,
}
impl SourceSeal {
    fn capture(
        root: &OwnO0NominalOutputDirectory,
        source: &str,
        proof: &VerifiedProgram,
    ) -> PublicationResult<Self> {
        let name = root.leaf(source)?;
        let named = fs::symlink_metadata(&name).map_err(io)?;
        if !named.is_file() || named.len() > MAX_SOURCE_BYTES {
            return Err("nominal publication requires a regular source of at most 16 MiB".into());
        }
        let id = Identity::of(&named);
        let file = OpenOptions::new()
            .read(true)
            .custom_flags(NOFOLLOW | NONBLOCK)
            .open(&name)
            .map_err(io)?;
        if id.uid != root.id.uid || id.dev != root.id.dev {
            return Err("nominal publication source owner/device differs".into());
        }
        exact_identity(&file, &name, id)?;
        let bytes = read_exact(&file, id.len)?;
        let source = Self {
            name,
            file,
            id,
            bytes,
        };
        source.check(root, proof)?;
        Ok(source)
    }
    fn check(
        &self,
        root: &OwnO0NominalOutputDirectory,
        proof: &VerifiedProgram,
    ) -> PublicationResult<()> {
        root.check()?;
        if self.name.parent() != Some(root.anchor().as_path()) {
            return Err("nominal publication detached source directory".into());
        }
        exact_identity(&self.file, &self.name, self.id)?;
        if read_exact(&self.file, self.id.len)? != self.bytes {
            return Err("nominal publication original source bytes differ".into());
        }
        exact_identity(&self.file, &self.name, self.id)?;
        let source = std::str::from_utf8(&self.bytes).map_err(|e| e.to_string())?;
        let syntax = rable_syntax::parse(source)
            .map_err(|e| format!("nominal publication source syntax: {e:?}"))?;
        let mir = rable_mir::lower(&syntax)
            .map_err(|e| format!("nominal publication source MIR: {e:?}"))?;
        if &mir != proof.program() {
            return Err("nominal publication original source/proof MIR differs".into());
        }
        Ok(())
    }
}

/// Separate source-bound authority for installing non-executable model data.
/// It is created only from the original proof and an actual single source
/// leaf (regular file at most 16 MiB), never from a summary, public opaque held model or caller bytes.
/// The original ordinary Build and native execution are not admitted here.
///
/// ```compile_fail
/// use rable_codegen::{OwnO0NominalNonexecutingArtifact, OwnO0Route, publish_experimental_own_o0};
/// fn cannot_publish(model: &OwnO0NominalNonexecutingArtifact<'_, '_>, proof: &rable_logic::VerifiedProgram) {
///     let _ = publish_experimental_own_o0(model, proof, OwnO0Route::NominalSumCopy, std::path::Path::new(""));
/// }
/// ```
pub struct OwnO0NominalNonexecutingArtifact<'p, 'd> {
    root: &'d OwnO0NominalOutputDirectory,
    source: SourceSeal,
    held: Held<'p>,
}
impl std::fmt::Debug for OwnO0NominalNonexecutingArtifact<'_, '_> {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        out.debug_struct("OwnO0NominalNonexecutingArtifact")
            .field("report", self.report())
            .finish_non_exhaustive()
    }
}
pub fn prepare_experimental_own_o0_nominal_nonexecuting<'p, 'd>(
    proof: &'p VerifiedProgram,
    root: &'d OwnO0NominalOutputDirectory,
    source_leaf: &str,
) -> PublicationResult<OwnO0NominalNonexecutingArtifact<'p, 'd>> {
    original_entry(proof)?;
    let source = SourceSeal::capture(root, source_leaf, proof)?;
    let held = Held::capture(proof).map_err(|e| e.to_string())?;
    source.check(root, proof)?;
    Ok(OwnO0NominalNonexecutingArtifact { root, source, held })
}
impl OwnO0NominalNonexecutingArtifact<'_, '_> {
    pub fn report(&self) -> &OwnO0UnifiedNominalCallModelReport {
        &self.held.evidence.report
    }
    pub fn check_binding(&self, proof: &VerifiedProgram) -> PublicationResult<()> {
        self.held.replay(proof)?;
        self.source.check(self.root, proof)
    }
    /// Installs exactly the retained model-checked image in the already held
    /// private directory with mode 0600. The destination is a single absent
    /// leaf, never overwritten; no executable chmod, generated execution,
    /// returned bytes/path, re-emission or fallback.
    pub fn publish_nonexecuting(
        &self,
        proof: &VerifiedProgram,
        destination_leaf: &str,
    ) -> PublicationResult<()> {
        Staged::prepare(self, proof, destination_leaf)?.install(self, proof)
    }
}

// Internal typed stage authority. The older nominal/nonexec and Build
// paths retain their original concrete proof/source checks. Mixed Build
// is a separate fresh model/source artifact, never a caller byte slice.
#[derive(Clone, Copy)]
enum StageAuthority<'a, 'p, 'd> {
    Nominal(&'a OwnO0NominalNonexecutingArtifact<'p, 'd>),
    #[cfg(feature = "own-o0-nominal-mixed-build-output")]
    Mixed(&'a OwnO0MixedBuildArtifact<'p, 'd>),
}
impl<'a, 'p, 'd> StageAuthority<'a, 'p, 'd> {
    fn root(&self) -> &'d OwnO0NominalOutputDirectory {
        match self {
            Self::Nominal(a) => a.root,
            #[cfg(feature = "own-o0-nominal-mixed-build-output")]
            Self::Mixed(a) => a.root,
        }
    }
    fn check_binding(&self, proof: &VerifiedProgram) -> PublicationResult<()> {
        match self {
            Self::Nominal(a) => a.check_binding(proof),
            #[cfg(feature = "own-o0-nominal-mixed-build-output")]
            Self::Mixed(a) => a.check_binding(proof),
        }
    }
    fn write_image(&self, file: &mut File) -> PublicationResult<()> {
        match self {
            Self::Nominal(a) => file.write_all(&a.held.sealed_image).map_err(io)?,
            #[cfg(feature = "own-o0-nominal-mixed-build-output")]
            Self::Mixed(a) => a.certificate.write_sealed_stage_image(file).map_err(io)?,
        }
        file.flush().map_err(io)
    }
    fn image_len(&self) -> usize {
        match self {
            Self::Nominal(a) => a.held.sealed_image.len(),
            #[cfg(feature = "own-o0-nominal-mixed-build-output")]
            Self::Mixed(a) => a.certificate.sealed_stage_len(),
        }
    }
    fn same_image(&self, readback: &[u8]) -> bool {
        match self {
            Self::Nominal(a) => readback == a.held.sealed_image,
            #[cfg(feature = "own-o0-nominal-mixed-build-output")]
            Self::Mixed(a) => a.certificate.matches_sealed_stage_image(readback),
        }
    }
    fn matches_nominal(&self, a: &OwnO0NominalNonexecutingArtifact<'_, '_>) -> bool {
        matches!(self,Self::Nominal(old) if std::ptr::eq(*old,a))
    }
    #[cfg(feature = "own-o0-nominal-mixed-build-output")]
    fn matches_mixed(&self, a: &OwnO0MixedBuildArtifact<'_, '_>) -> bool {
        matches!(self,Self::Mixed(old) if std::ptr::eq(*old,a))
    }
}
struct Staged<'a, 'p, 'd> {
    artifact: StageAuthority<'a, 'p, 'd>,
    destination: PathBuf,
    temp: tempfile::TempDir,
    directory: File,
    directory_id: Identity,
    file: File,
    image_id: Identity,
}
impl<'a, 'p, 'd> Staged<'a, 'p, 'd> {
    fn prepare(
        a: &'a OwnO0NominalNonexecutingArtifact<'p, 'd>,
        proof: &VerifiedProgram,
        leaf: &str,
    ) -> PublicationResult<Self> {
        Self::prepare_bound(StageAuthority::Nominal(a), proof, leaf)
    }
    fn prepare_bound(
        artifact: StageAuthority<'a, 'p, 'd>,
        proof: &VerifiedProgram,
        leaf: &str,
    ) -> PublicationResult<Self> {
        artifact.check_binding(proof)?;
        let root = artifact.root();
        let destination = root.leaf(leaf)?;
        absent(&destination)?;
        let temp = tempfile::Builder::new()
            .prefix(".rable-nominal-nonexec-")
            .permissions(fs::Permissions::from_mode(0o700))
            .tempdir_in(root.anchor())
            .map_err(io)?;
        fs::set_permissions(temp.path(), fs::Permissions::from_mode(0o700)).map_err(io)?;
        let directory = OpenOptions::new()
            .read(true)
            .custom_flags(DIRECTORY_NOFOLLOW)
            .open(temp.path())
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
        file.set_permissions(fs::Permissions::from_mode(0o600))
            .map_err(io)?;
        artifact.write_image(&mut file)?;
        let directory_id = Identity::of(&directory.metadata().map_err(io)?);
        let image_id = Identity::of(&file.metadata().map_err(io)?);
        let s = Self {
            artifact,
            destination,
            temp,
            directory,
            directory_id,
            file,
            image_id,
        };
        s.check()?;
        Ok(s)
    }
    fn path(&self) -> PathBuf {
        fd_path(&self.directory).join("image")
    }
    fn identity_mode(&self, mode: u32) -> PublicationResult<()> {
        let root = self.artifact.root();
        root.check()?;
        let dir = self.directory.metadata().map_err(io)?;
        let named = fs::symlink_metadata(self.temp.path()).map_err(io)?;
        if !dir.is_dir()
            || !named.is_dir()
            || Identity::of(&dir) != self.directory_id
            || Identity::of(&named) != self.directory_id
            || self.directory_id.uid != root.id.uid
            || self.directory_id.dev != root.id.dev
            || self.directory_id.mode & 0o7777 != 0o700
            || self.temp.path().parent() != Some(root.anchor().as_path())
            || self.destination.parent() != Some(root.anchor().as_path())
        {
            return Err("nominal publication stage directory identity/owner/mode differs".into());
        }
        exact_identity(&self.file, &self.path(), self.image_id)?;
        if self.image_id.uid != self.directory_id.uid
            || self.image_id.dev != self.directory_id.dev
            || self.image_id.mode & 0o7777 != mode
            || self.image_id.len != self.artifact.image_len() as u64
        {
            return Err("nominal publication staged image metadata differs".into());
        }
        let names = fs::read_dir(fd_path(&self.directory))
            .map_err(io)?
            .map(|e| e.map(|e| e.file_name()).map_err(io))
            .collect::<PublicationResult<BTreeSet<_>>>()?;
        if names != [std::ffi::OsString::from("image")].into() {
            return Err("nominal publication stage inventory differs".into());
        }
        Ok(())
    }
    fn check_mode(&self, mode: u32) -> PublicationResult<()> {
        self.identity_mode(mode)?;
        if !self
            .artifact
            .same_image(&read_exact(&self.file, self.image_id.len)?)
        {
            return Err("nominal publication staged readback differs".into());
        }
        self.identity_mode(mode)
    }
    fn check(&self) -> PublicationResult<()> {
        self.check_mode(0o600)
    }
    fn install(
        self,
        a: &OwnO0NominalNonexecutingArtifact<'_, '_>,
        proof: &VerifiedProgram,
    ) -> PublicationResult<()> {
        if !self.artifact.matches_nominal(a) || !std::ptr::eq(a.held.proof, proof) {
            return Err("nominal publication detached artifact/proof".into());
        }
        self.check()?;
        a.check_binding(proof)?;
        self.check()?;
        // Final fallible operation. Both names remain FD-anchored. The
        // private same-parent stage is removed on drop, no untrusted deletion.
        fs::hard_link(self.path(), &self.destination)
            .map_err(|e| format!("nominal publication cannot publish: {e}"))?;
        Ok(())
    }
}

#[cfg(feature = "own-o0-nominal-mixed-build-output")]
mod mixed_build_output {
    include!("nominal_mixed_build_output.rs");
}
#[cfg(feature = "own-o0-nominal-mixed-build-output")]
pub use mixed_build_output::{OwnO0MixedBuildArtifact, prepare_experimental_own_o0_mixed_build};

#[cfg(feature = "own-o0-nominal-build-output")]
mod build_output {
    include!("nominal_build_output.rs");
}
#[cfg(feature = "own-o0-nominal-build-output")]
pub use build_output::{OwnO0NominalBuildArtifact, prepare_experimental_own_o0_nominal_build};

#[cfg(test)]
#[test]
fn exact_nominal_nonexecuting_real_stage_source_and_directory_tampering() {
    let src = register_tests::NOMINAL;
    let p = proof(src);
    let other = proof(src);
    let outer = tempfile::tempdir().unwrap();
    let dir = outer.path().join("private");
    let swapped = outer.path().join("swapped");
    fs::create_dir(&dir).unwrap();
    fs::set_permissions(&dir, fs::Permissions::from_mode(0o700)).unwrap();
    let source = dir.join("source.rb");
    fs::write(&source, src).unwrap();
    let root = OwnO0NominalOutputDirectory::open_private(&dir).unwrap();
    let a = prepare_experimental_own_o0_nominal_nonexecuting(&p, &root, "source.rb").unwrap();
    let b = prepare_experimental_own_o0_nominal_nonexecuting(&other, &root, "source.rb").unwrap();
    let s = Staged::prepare(&a, &p, "exact").unwrap();
    let id = s.image_id;
    s.install(&a, &p).unwrap();
    let out = dir.join("exact");
    assert!(Identity::of(&fs::symlink_metadata(&out).unwrap()) == id);
    assert_eq!(fs::read(&out).unwrap(), a.held.sealed_image);
    fs::remove_file(out).unwrap();
    let s = Staged::prepare(&a, &p, "out").unwrap();
    assert!(s.install(&b, &other).unwrap_err().contains("detached"));
    for case in 0..6 {
        let s = Staged::prepare(&a, &p, "out").unwrap();
        match case {
            0 => {
                s.file.write_at(&[a.held.sealed_image[0] ^ 1], 0).unwrap();
            }
            1 => {
                s.file
                    .set_permissions(fs::Permissions::from_mode(0o400))
                    .unwrap();
            }
            2 => {
                fs::hard_link(s.path(), fd_path(&s.directory).join("alias")).unwrap();
            }
            3 => {
                fs::rename(s.path(), fd_path(&s.directory).join("old")).unwrap();
                fs::write(s.path(), &a.held.sealed_image).unwrap();
                fs::set_permissions(s.path(), fs::Permissions::from_mode(0o600)).unwrap();
            }
            4 => {
                fs::remove_file(s.path()).unwrap();
                std::os::unix::fs::symlink(&source, s.path()).unwrap();
            }
            5 => {
                s.directory
                    .set_permissions(fs::Permissions::from_mode(0o750))
                    .unwrap();
            }
            _ => unreachable!(),
        }
        let e = s.install(&a, &p).unwrap_err();
        assert!(
            e.contains(match case {
                0 => "readback differs",
                5 => "stage directory identity",
                _ => "file identity/extent/mode differs",
            }),
            "{case}: {e}"
        );
        assert!(!dir.join("out").exists());
        assert_eq!(fs::read_dir(&dir).unwrap().count(), 1);
    }
    let s = Staged::prepare(&a, &p, "out").unwrap();
    fs::write(dir.join("out"), b"late").unwrap();
    assert!(s.install(&a, &p).unwrap_err().contains("cannot publish"));
    assert_eq!(fs::read(dir.join("out")).unwrap(), b"late");
    let s = Staged::prepare(&a, &p, "changed").unwrap();
    let mut bytes = src.as_bytes().to_vec();
    bytes[0] ^= 1;
    fs::write(&source, &bytes).unwrap();
    assert!(
        s.install(&a, &p)
            .unwrap_err()
            .contains("source bytes differ")
    );
    fs::write(&source, src).unwrap();
    let s = Staged::prepare(&a, &p, "different").unwrap();
    fs::rename(&dir, &swapped).unwrap();
    fs::create_dir(&dir).unwrap();
    fs::set_permissions(&dir, fs::Permissions::from_mode(0o700)).unwrap();
    assert!(s.install(&a, &p).is_err());
    assert!(root.check().is_err());
    assert_eq!(fs::read_dir(&dir).unwrap().count(), 0);
    assert_eq!(fs::read_dir(&swapped).unwrap().count(), 2);
    assert!(!swapped.join("different").exists());
}
