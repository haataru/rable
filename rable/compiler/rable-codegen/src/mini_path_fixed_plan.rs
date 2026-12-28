//! Fixed private file-compiler acceptance catalog. No compiler or target child
//! is launched here. Test-only independent expectation and file identity
//! checks will be consumed by the sealed physical gate after actual model
//! acceptance. A caller cannot supply a source string or a path.
use rable_semantics::{ElfObservation, model_closed_mini_target_elf};
use std::fs::{self, File, OpenOptions};
use std::io::Write;
use std::os::unix::fs::{FileExt, MetadataExt, OpenOptionsExt, PermissionsExt};
use std::path::Path;
use tempfile::TempDir;

const EXISTING: &[u8] = b"preexisting fixed fixture: do not replace\n";
const O_NOFOLLOW: i32 = 0o400000;
const O_DIRECTORY: i32 = 0o200000;
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum FixedPathCase {
    Literal,
    Product,
    Binding,
    Wrap,
    Malformed,
    Existing,
}
#[derive(Clone, Copy)]
pub(super) struct FixedPathSpec {
    pub input: &'static str,
    pub output: &'static str,
    pub source: &'static [u8],
    pub compiler_exit: u8,
    /// Expected postfix for the independent target-byte oracle. Even the
    /// existing-output case must compile, then refuse create-new.
    pub bytecode: Option<&'static [(u8, u8)]>,
    pub full_target_exit: Option<u64>,
    pub existing: Option<&'static [u8]>,
}
impl FixedPathCase {
    pub(super) const ALL: [Self; 6] = [
        Self::Literal,
        Self::Product,
        Self::Binding,
        Self::Wrap,
        Self::Malformed,
        Self::Existing,
    ];
    pub(super) fn spec(self) -> FixedPathSpec {
        match self {
            Self::Literal => FixedPathSpec {
                input: "literal.src",
                output: "literal.elf",
                source: b"return 42;",
                compiler_exit: 0,
                bytecode: Some(&[(1, 42), (7, 0)]),
                full_target_exit: Some(42),
                existing: None,
            },
            Self::Product => FixedPathSpec {
                input: "product.src",
                output: "product.elf",
                source: b"return 6*7;",
                compiler_exit: 0,
                bytecode: Some(&[(1, 6), (1, 7), (5, 0), (7, 0)]),
                full_target_exit: Some(42),
                existing: None,
            },
            Self::Binding => FixedPathSpec {
                input: "binding.src",
                output: "binding.elf",
                source: b"let a=7;return a*6;",
                compiler_exit: 0,
                bytecode: Some(&[(1, 7), (6, 0), (2, 0), (1, 6), (5, 0), (7, 0)]),
                full_target_exit: Some(42),
                existing: None,
            },
            Self::Wrap => FixedPathSpec {
                input: "wrap.src",
                output: "wrap.elf",
                source: b"return 0-1;",
                compiler_exit: 0,
                bytecode: Some(&[(1, 0), (1, 1), (4, 0), (7, 0)]),
                full_target_exit: Some(u64::MAX),
                existing: None,
            },
            Self::Malformed => FixedPathSpec {
                input: "malformed.src",
                output: "malformed.elf",
                source: b"return a;",
                compiler_exit: 2,
                bytecode: None,
                full_target_exit: None,
                existing: None,
            },
            Self::Existing => FixedPathSpec {
                input: "existing.src",
                output: "existing.elf",
                source: b"return 1+2*3;",
                compiler_exit: 135,
                bytecode: Some(&[(1, 1), (1, 2), (3, 0), (1, 3), (5, 0), (7, 0)]),
                full_target_exit: Some(9),
                existing: Some(EXISTING),
            },
        }
    }
}

// Independent literal fixture oracle. It never writes a target file and is
// never used as the compiler result. Every actual target byte must match
// the result of the retained compiler and the independently modeled path.
pub(super) fn expected_target(case: FixedPathCase) -> Option<Vec<u8>> {
    let code = case.spec().bytecode?;
    let extent = 184 + 8 * code.len();
    let mut out = vec![0; extent];
    fn put(dst: &mut [u8], at: usize, bytes: &[u8]) {
        dst[at..at + bytes.len()].copy_from_slice(bytes);
    }
    put(&mut out, 0, b"\x7fELF\x02\x01\x01");
    put(&mut out, 16, &2u16.to_le_bytes());
    put(&mut out, 18, &62u16.to_le_bytes());
    put(&mut out, 20, &1u32.to_le_bytes());
    put(&mut out, 24, &0x4000b0u64.to_le_bytes());
    put(&mut out, 32, &64u64.to_le_bytes());
    put(&mut out, 52, &64u16.to_le_bytes());
    put(&mut out, 54, &56u16.to_le_bytes());
    put(&mut out, 56, &2u16.to_le_bytes());
    put(&mut out, 64, &1u32.to_le_bytes());
    put(&mut out, 68, &5u32.to_le_bytes());
    put(&mut out, 80, &0x400000u64.to_le_bytes());
    put(&mut out, 88, &0x400000u64.to_le_bytes());
    put(&mut out, 96, &(extent as u64).to_le_bytes());
    put(&mut out, 104, &(extent as u64).to_le_bytes());
    put(&mut out, 112, &4096u64.to_le_bytes());
    put(&mut out, 120, &0x6474e551u32.to_le_bytes());
    put(&mut out, 124, &6u32.to_le_bytes());
    put(&mut out, 168, &16u64.to_le_bytes());
    put(
        &mut out,
        176,
        &[0x48, 0x83, 0xec, 0x20, 0x48, 0x89, 0xe5, 0x90],
    );
    for (i, &(op, arg)) in code.iter().enumerate() {
        let bytes = match op {
            1 => [0x68, arg, 0, 0, 0, 0x90, 0x90, 0x90],
            2 => [0xff, 0x75, arg * 8, 0x90, 0x90, 0x90, 0x90, 0x90],
            3 => [0x59, 0x58, 0x48, 0x01, 0xc8, 0x50, 0x90, 0x90],
            4 => [0x59, 0x58, 0x48, 0x29, 0xc8, 0x50, 0x90, 0x90],
            5 => [0x59, 0x58, 0x48, 0x0f, 0xaf, 0xc1, 0x50, 0x90],
            6 => [0x58, 0x48, 0x89, 0x45, arg * 8, 0x90, 0x90, 0x90],
            7 => [0x5f, 0xb8, 0x3c, 0, 0, 0, 0x0f, 0x05],
            _ => unreachable!("fixed literal oracle"),
        };
        put(&mut out, 184 + i * 8, &bytes);
    }
    Some(out)
}

/// A fixed target must match both the model of the actual compiler output
/// (separately supplied by the path gate) and this independent oracle.
/// Decode it as data, not a Linux process. Full RDI and low byte differ
/// deliberately for the wrapping arithmetic fixture.
pub(super) fn compare_target(
    case: FixedPathCase,
    actual: &[u8],
    modeled: &[u8],
) -> Result<ElfObservation, String> {
    let spec = case.spec();
    let want = expected_target(case).ok_or("no target for malformed fixed source")?;
    if actual != modeled || actual != want {
        return Err("fixed actual/model/oracle target bytes differ".into());
    }
    let observation = model_closed_mini_target_elf(actual, 1024)?;
    let full = spec.full_target_exit.ok_or("fixed target status absent")?;
    if observation.exit_arg != full || observation.exit != full as u8 {
        return Err("fixed decoded target result differs".into());
    }
    Ok(observation)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Identity {
    dev: u64,
    ino: u64,
    uid: u32,
    mode: u32,
    len: u64,
    nlink: u64,
}
impl Identity {
    fn from(m: &fs::Metadata) -> Self {
        Self {
            dev: m.dev(),
            ino: m.ino(),
            uid: m.uid(),
            mode: m.mode(),
            len: m.len(),
            nlink: m.nlink(),
        }
    }
}
struct Held {
    file: File,
    identity: Identity,
}
impl Held {
    fn open(path: &Path, expected_len: usize, mode: u32, uid: u32) -> Result<Self, String> {
        let file = OpenOptions::new()
            .read(true)
            .custom_flags(O_NOFOLLOW)
            .open(path)
            .map_err(|why| why.to_string())?;
        let meta = file.metadata().map_err(|why| why.to_string())?;
        let identity = Identity::from(&meta);
        if !meta.is_file()
            || meta.nlink() != 1
            || meta.uid() != uid
            || meta.mode() & 0o7777 != mode
            || meta.len() != expected_len as u64
            || Identity::from(&fs::symlink_metadata(path).map_err(|why| why.to_string())?)
                != identity
        {
            return Err("fixed file identity, mode, owner or extent differs".into());
        }
        Ok(Self { file, identity })
    }
    fn check(&self, path: &Path, expected: &[u8]) -> Result<(), String> {
        let path_id = Identity::from(&fs::symlink_metadata(path).map_err(|why| why.to_string())?);
        if path_id != self.identity
            || Identity::from(&self.file.metadata().map_err(|why| why.to_string())?)
                != self.identity
            || self.identity.len != expected.len() as u64
        {
            return Err("fixed held/path identity differs".into());
        }
        let mut bytes = vec![0; expected.len()];
        self.file
            .read_exact_at(&mut bytes, 0)
            .map_err(|why| why.to_string())?;
        if bytes != expected {
            return Err("fixed held file bytes differ".into());
        }
        if Identity::from(&self.file.metadata().map_err(|why| why.to_string())?) != self.identity
            || Identity::from(&fs::symlink_metadata(path).map_err(|why| why.to_string())?)
                != self.identity
        {
            return Err("fixed held/path changed while reading".into());
        }
        Ok(())
    }
}
fn absent(path: &Path) -> Result<(), String> {
    match fs::symlink_metadata(path) {
        Err(why) if why.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Ok(_) => Err("fixed output must not exist".into()),
        Err(why) => Err(why.to_string()),
    }
}
fn create(path: &Path, bytes: &[u8], mode: u32, uid: u32) -> Result<Held, String> {
    let mut file = OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .custom_flags(O_NOFOLLOW)
        .open(path)
        .map_err(|why| why.to_string())?;
    file.write_all(bytes).map_err(|why| why.to_string())?;
    file.flush().map_err(|why| why.to_string())?;
    file.set_permissions(fs::Permissions::from_mode(mode))
        .map_err(|why| why.to_string())?;
    // Reopen read-only, retaining identity of the originally created inode.
    let original = Identity::from(&file.metadata().map_err(|why| why.to_string())?);
    let held = Held::open(path, bytes.len(), mode, uid)?;
    if held.identity != original {
        return Err("fixed created file inode changed".into());
    }
    held.check(path, bytes)?;
    Ok(held)
}

struct Staged {
    case: FixedPathCase,
    input: Held,
    existing: Option<Held>,
}

/// A private fixed directory with immutable source files and one existing
/// sentinel. There is no generic path getter or process launch API.
pub(super) struct FixedBatch {
    dir: TempDir,
    dir_handle: File,
    uid: u32,
    dir_dev: u64,
    dir_ino: u64,
    files: Vec<Staged>,
}
impl FixedBatch {
    pub(super) fn stage() -> Result<Self, String> {
        let dir = tempfile::Builder::new()
            .prefix("rable-fixed-mini-")
            .permissions(fs::Permissions::from_mode(0o700))
            .tempdir()
            .map_err(|why| why.to_string())?;
        let meta = fs::symlink_metadata(dir.path()).map_err(|why| why.to_string())?;
        if !meta.is_dir() || meta.mode() & 0o7777 != 0o700 {
            return Err("fixed fixture directory not private".into());
        }
        let dir_handle = OpenOptions::new()
            .read(true)
            .custom_flags(O_NOFOLLOW | O_DIRECTORY)
            .open(dir.path())
            .map_err(|why| why.to_string())?;
        let uid = meta.uid();
        let mut files = Vec::new();
        for case in FixedPathCase::ALL {
            let spec = case.spec();
            let input = create(&dir.path().join(spec.input), spec.source, 0o400, uid)?;
            let existing = spec
                .existing
                .map(|bytes| create(&dir.path().join(spec.output), bytes, 0o600, uid))
                .transpose()?;
            files.push(Staged {
                case,
                input,
                existing,
            });
        }
        let result = Self {
            dir,
            dir_handle,
            uid,
            dir_dev: meta.dev(),
            dir_ino: meta.ino(),
            files,
        };
        result.check_initial()?;
        result.check_inventory(&[])?;
        Ok(result)
    }
    /// The future runner must check the exact directory inventory after
    /// each monotonically completed prefix of the closed case catalog.
    /// No extra output, input replacement, or unrelated file is admitted.
    pub(super) fn check_inventory(&self, completed: &[FixedPathCase]) -> Result<(), String> {
        self.check_directory()?;
        if completed.len() > FixedPathCase::ALL.len()
            || completed != &FixedPathCase::ALL[..completed.len()]
        {
            return Err("fixed completed cases are not exact chronological prefix".into());
        }
        let mut wanted = std::collections::BTreeSet::new();
        for entry in &self.files {
            let spec = entry.case.spec();
            wanted.insert(spec.input.to_owned());
            entry
                .input
                .check(&self.dir.path().join(spec.input), spec.source)?;
            if spec.existing.is_some()
                || (spec.compiler_exit == 0 && completed.contains(&entry.case))
            {
                wanted.insert(spec.output.to_owned());
            }
            if let (Some(held), Some(bytes)) = (&entry.existing, spec.existing) {
                held.check(&self.dir.path().join(spec.output), bytes)?;
            }
        }
        let actual = fs::read_dir(self.dir.path())
            .map_err(|why| why.to_string())?
            .map(|entry| {
                entry
                    .map_err(|why| why.to_string())?
                    .file_name()
                    .into_string()
                    .map_err(|_| "fixed directory entry not ASCII".to_owned())
            })
            .collect::<Result<std::collections::BTreeSet<_>, _>>()?;
        if actual != wanted {
            return Err("fixed directory inventory differs".into());
        }
        self.check_directory()
    }
    fn check_directory(&self) -> Result<(), String> {
        for meta in [
            fs::symlink_metadata(self.dir.path()).map_err(|why| why.to_string())?,
            self.dir_handle.metadata().map_err(|why| why.to_string())?,
        ] {
            if !meta.is_dir()
                || meta.mode() & 0o7777 != 0o700
                || meta.uid() != self.uid
                || meta.dev() != self.dir_dev
                || meta.ino() != self.dir_ino
            {
                return Err("fixed private directory baseline differs".into());
            }
        }
        Ok(())
    }
    pub(super) fn check_initial(&self) -> Result<(), String> {
        self.check_directory()?;
        for entry in &self.files {
            let spec = entry.case.spec();
            entry
                .input
                .check(&self.dir.path().join(spec.input), spec.source)?;
            let output = self.dir.path().join(spec.output);
            match (&entry.existing, spec.existing) {
                (Some(held), Some(bytes)) => held.check(&output, bytes)?,
                (None, None) => absent(&output)?,
                _ => return Err("fixed existing fixture state differs".into()),
            }
        }
        Ok(())
    }
    /// Check only a particular fixed case's initial state, never resolve an
    /// externally supplied path. All source inodes remain immutable.
    pub(super) fn check_before_case(&self, case: FixedPathCase) -> Result<(), String> {
        self.check_directory()?;
        for entry in &self.files {
            let spec = entry.case.spec();
            entry
                .input
                .check(&self.dir.path().join(spec.input), spec.source)?;
        }
        let entry = self
            .files
            .iter()
            .find(|f| f.case == case)
            .ok_or("unknown fixed case")?;
        let spec = case.spec();
        let output = self.dir.path().join(spec.output);
        match (&entry.existing, spec.existing) {
            (Some(held), Some(bytes)) => held.check(&output, bytes),
            (None, None) => absent(&output),
            _ => Err("fixed existing fixture state differs".into()),
        }
    }

    /// Data-only postcondition checker, not permission to run a process.
    /// The future sealed path gate supplies actual child status and model
    /// bytes; success returns a held, non-executable verified target.
    pub(super) fn check_after_case(
        &self,
        case: FixedPathCase,
        exit: u8,
        modeled: &[u8],
    ) -> Result<Option<FixedTarget<'_>>, String> {
        self.check_directory()?;
        let spec = case.spec();
        if exit != spec.compiler_exit {
            return Err("fixed compiler exit status differs".into());
        }
        for entry in &self.files {
            let s = entry.case.spec();
            entry
                .input
                .check(&self.dir.path().join(s.input), s.source)?;
        }
        let output = self.dir.path().join(spec.output);
        if exit != 0 {
            if let Some(old) = spec.existing {
                let entry = self
                    .files
                    .iter()
                    .find(|f| f.case == case)
                    .ok_or("fixed case absent")?;
                entry
                    .existing
                    .as_ref()
                    .ok_or("fixed sentinel absent")?
                    .check(&output, old)?;
                // Existing output was not generated or authorized for launch.
                if !modeled.is_empty() {
                    return Err("existing case unexpectedly wrote bytes".into());
                }
            } else {
                absent(&output)?;
                if !modeled.is_empty() {
                    return Err("malformed case unexpectedly wrote bytes".into());
                }
            }
            return Ok(None);
        }
        let len = expected_target(case)
            .ok_or("fixed successful target oracle absent")?
            .len();
        let mut held = Held::open(&output, len, 0o600, self.uid)?;
        let mut bytes = vec![0; len];
        held.file
            .read_exact_at(&mut bytes, 0)
            .map_err(|why| why.to_string())?;
        held.check(&output, &bytes)?;
        let observation = compare_target(case, &bytes, modeled)?;
        // Freeze the exact original inode as read-only data. Future target
        // execution is a different explicitly authorized sealed transition.
        held.file
            .set_permissions(fs::Permissions::from_mode(0o400))
            .map_err(|why| why.to_string())?;
        let current = Identity::from(&held.file.metadata().map_err(|why| why.to_string())?);
        if current.dev != held.identity.dev
            || current.ino != held.identity.ino
            || current.uid != held.identity.uid
            || current.len != held.identity.len
            || current.nlink != 1
            || current.mode & 0o7777 != 0o400
        {
            return Err("fixed target identity changed while freezing".into());
        }
        held.identity = current;
        let target = FixedTarget {
            batch: self,
            case,
            held,
            bytes,
            observation,
        };
        target.check_retained()?;
        Ok(Some(target))
    }
}

/// No executable permission, subprocess, arbitrary path or shared artifact
/// capability is returned by this data-only token.
pub(super) struct FixedTarget<'a> {
    batch: &'a FixedBatch,
    case: FixedPathCase,
    held: Held,
    bytes: Vec<u8>,
    observation: ElfObservation,
}
impl FixedTarget<'_> {
    pub(super) fn check_retained(&self) -> Result<(), String> {
        self.batch.check_directory()?;
        let spec = self.case.spec();
        self.held
            .check(&self.batch.dir.path().join(spec.output), &self.bytes)?;
        if self.held.identity.mode & 0o7777 != 0o400
            || compare_target(self.case, &self.bytes, &self.bytes)? != self.observation
        {
            return Err("fixed retained target changed".into());
        }
        Ok(())
    }
}

#[test]
fn fixed_native_acceptance_catalog_and_target_oracles_without_launch() {
    let mut paths = std::collections::BTreeSet::new();
    for case in FixedPathCase::ALL {
        let spec = case.spec();
        for name in [spec.input, spec.output] {
            assert!(
                name.len() <= 32 && name.is_ascii() && !name.contains('/') && !name.contains('\\')
            );
            assert!(paths.insert(name));
        }
        assert!(spec.source.len() <= 64);
        if let Some(bytes) = expected_target(case) {
            // Pure independent fixture oracle test only: no compiler output
            // claim, file creation, permissions change or process execution.
            let observed = compare_target(case, &bytes, &bytes).unwrap();
            assert_eq!(observed.exit_arg, spec.full_target_exit.unwrap());
            let mut corrupted = bytes.clone();
            corrupted[0] ^= 1;
            assert!(compare_target(case, &corrupted, &bytes).is_err());
        } else {
            assert!(compare_target(case, &[], &[]).is_err());
        }
    }
    assert_ne!(
        expected_target(FixedPathCase::Literal),
        expected_target(FixedPathCase::Product)
    );
    assert_ne!(
        expected_target(FixedPathCase::Product),
        expected_target(FixedPathCase::Binding)
    );
}

#[test]
fn fixed_file_stage_and_failure_checks_without_compiler_or_target_launch() {
    let batch = FixedBatch::stage().unwrap();
    batch.check_initial().unwrap();
    batch.check_inventory(&[]).unwrap();
    assert!(batch.check_inventory(&[FixedPathCase::Wrap]).is_err());
    for case in FixedPathCase::ALL {
        batch.check_before_case(case).unwrap();
    }
    // Synthetic failure postconditions exercise only the checker. A native
    // acceptance later must obtain these statuses from the exact process.
    assert!(
        batch
            .check_after_case(FixedPathCase::Malformed, 2, &[])
            .unwrap()
            .is_none()
    );
    assert!(
        batch
            .check_after_case(FixedPathCase::Existing, 135, &[])
            .unwrap()
            .is_none()
    );
    assert!(
        batch
            .check_after_case(FixedPathCase::Existing, 0, &[])
            .is_err()
    );
    assert!(
        batch
            .check_after_case(FixedPathCase::Literal, 0, &[])
            .is_err()
    );
}
// The sole no-launch constructor for the exact six-case acceptance token.
// This type owns the original linked inode; it has no path or launch API.
// FixedTarget remains a separate data-only physical postcondition token.
struct FixedModelPreflight {
    compiler: crate::buffer_link::path_pair_link::PrivatePathLink,
    cases: Vec<FixedCaseEvidence>,
}
struct FixedCaseEvidence {
    case: FixedPathCase,
    delivered: Vec<u8>,
    proposed: Vec<u8>,
    target: Option<ElfObservation>,
}
mod source_project {
    include!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../rable-logic/tests/support/mini_path_project.rs"
    ));
}
impl FixedModelPreflight {
    fn prepare() -> Result<Self, String> {
        use crate::buffer_link::path_pair_link::link_private_path_image;
        use rable_logic::file_fold::{compare_path_image_transport, verify_path_image};
        use rable_mir::pure_file_fold::lower_path_image_project;
        use rable_semantics::{
            FileClosePolicy, FileOpenPolicy, model_closed_path_image_elf,
            path_image_transport::{
                PathImageInputTerminal, PathImageOwner, PathImageRead, PathImageTransportPolicy,
                PathImageTransportStop, PathImageWrite, PathWriterCreate,
            },
        };
        let compiler = link_private_path_image()?;
        let source = source_project::modules();
        let plan = lower_path_image_project(&source).map_err(|why| format!("{why:?}"))?;
        if plan.project_modules() != Some(source.as_slice()) {
            return Err("fixed original project differs".into());
        }
        let verified = verify_path_image(&plan).map_err(|why| format!("{why:?}"))?;
        let mut cases = Vec::new();
        let (bytes, catalog) = compiler.checked_catalog()?;
        for case in FixedPathCase::ALL {
            let spec = case.spec();
            let reads: Vec<_> = spec
                .source
                .chunks(16)
                .map(PathImageRead::Data)
                .chain([PathImageRead::Eof])
                .collect();
            let want = expected_target(case);
            let create = match (spec.compiler_exit, spec.existing) {
                (0, None) => Some(PathWriterCreate::Created),
                (135, Some(_)) => Some(PathWriterCreate::Exists),
                (2, None) => None,
                _ => return Err("fixed catalog inconsistent create outcome".into()),
            };
            let writes = if spec.compiler_exit == 0 {
                let size = want.as_ref().ok_or("fixed success oracle missing")?.len();
                if size % 8 != 0 {
                    return Err("fixed success oracle extent is not word aligned".into());
                }
                vec![PathImageWrite::Progress(8); size / 8]
            } else {
                vec![]
            };
            let policy = PathImageTransportPolicy {
                argc: 3,
                input: spec.input.as_bytes(),
                output: spec.output.as_bytes(),
                open: Some(FileOpenPolicy::Opened),
                reads: &reads,
                reader_close: Some(FileClosePolicy::Closed),
                create,
                writes: &writes,
                writer_close: (spec.compiler_exit == 0).then_some(FileClosePolicy::Closed),
            };
            let observed = model_closed_path_image_elf(bytes, 5_000_000, catalog.plan(), policy)
                .map_err(|why| format!("fixed {case:?}: {why}"))?;
            compare_path_image_transport(&verified, policy, &observed.transport)
                .map_err(|why| format!("fixed {case:?}: {why}"))?;
            let o = observed.transport;
            let stop = if spec.compiler_exit == 2 {
                PathImageTransportStop::SourceError(2)
            } else {
                PathImageTransportStop::Returned(spec.compiler_exit)
            };
            if observed.exit_arg != Some(u64::from(spec.compiler_exit))
                || !observed.live_buffers.is_empty()
                || o.owner != PathImageOwner::None
                || !o.reader_retired
                || o.reader_close != Some(FileClosePolicy::Closed)
                || o.input_terminal != Some(PathImageInputTerminal::Eof)
                || o.acquired != spec.source
                || o.unused_reads != 0
                || o.unused_writes != 0
                || o.stop != stop
                || o.create != create
            {
                return Err(format!(
                    "fixed {case:?}: incomplete retirement or source/status"
                ));
            }
            let target = match want {
                Some(want) => {
                    if observed.ordinary_calls != 40 {
                        return Err(format!("fixed {case:?}: incomplete ordinary callbacks"));
                    }
                    if spec.compiler_exit == 0 {
                        Some(compare_target(case, &o.delivered, &o.staged)?)
                    } else {
                        Some(compare_target(case, &o.staged, &want)?)
                    }
                }
                None => {
                    if observed.ordinary_calls != 1 || !o.staged.is_empty() {
                        return Err(format!("fixed {case:?}: source diagnostic emitted words"));
                    }
                    None
                }
            };
            if spec.compiler_exit == 0 {
                if !o.created
                    || !o.writer_retired
                    || o.writer_close != Some(FileClosePolicy::Closed)
                    || o.delivered != o.staged
                {
                    return Err(format!("fixed {case:?}: incomplete exact output"));
                }
            } else if o.created || !o.delivered.is_empty() || !o.writes.is_empty() {
                return Err(format!("fixed {case:?}: failed case wrote output"));
            }
            if compiler.checked_catalog()?.0 != bytes {
                return Err("retained compiler changed between fixed models".into());
            }
            cases.push(FixedCaseEvidence {
                case,
                delivered: o.delivered,
                proposed: o.staged,
                target,
            });
        }
        let preflight = Self { compiler, cases };
        preflight.check_retained()?;
        Ok(preflight)
    }

    fn check_retained(&self) -> Result<(), String> {
        self.compiler.checked_catalog()?;
        if self.cases.len() != FixedPathCase::ALL.len() {
            return Err("fixed preflight lacks exact complete catalog".into());
        }
        let mut successful = std::collections::BTreeSet::new();
        for (case, item) in FixedPathCase::ALL.into_iter().zip(&self.cases) {
            if item.case != case {
                return Err("fixed retained evidence order differs".into());
            }
            let spec = case.spec();
            if let Some(expected) = expected_target(case) {
                let observation = compare_target(case, &item.proposed, &expected)?;
                if item.target.as_ref() != Some(&observation) {
                    return Err("fixed retained target observation differs".into());
                }
            } else if item.target.is_some() || !item.proposed.is_empty() {
                return Err("fixed malformed case grew a proposed image".into());
            }
            if spec.compiler_exit == 0 {
                if item.delivered != item.proposed || !successful.insert(&item.delivered) {
                    return Err("fixed successful outputs differ or duplicate".into());
                }
            } else if !item.delivered.is_empty() {
                return Err("fixed erroneous case delivered output".into());
            }
        }
        if successful.len() != 4 {
            return Err("fixed preflight missing distinct successes".into());
        }
        Ok(())
    }

    // Not run by normal test/CI. A separate explicit opt-in permits only the
    // original compiler; generated targets remain non-executable data.
    fn run_fixed_physical(&self) -> Result<(), String> {
        let batch = FixedBatch::stage()?;
        self.run_fixed_physical_in(&batch)?;
        Ok(())
    }

    // Retain original successful output descriptors for the distinct target
    // acceptance; this can return only after all six physical cases pass.
    fn run_fixed_physical_in<'a>(
        &self,
        batch: &'a FixedBatch,
    ) -> Result<Vec<FixedTarget<'a>>, String> {
        self.check_retained()?;
        batch.check_initial()?;
        let mut completed = Vec::new();
        let mut targets: Vec<FixedTarget<'a>> = Vec::new();
        for evidence in &self.cases {
            let case = evidence.case;
            batch.check_inventory(&completed)?;
            for target in &targets {
                target.check_retained()?;
            }
            let request = FixedCompilerLaunch {
                preflight: self,
                batch,
                prior: &completed,
                case,
            };
            let exit = self.compiler.run_fixed_case(&request)?;
            if let Some(target) = batch.check_after_case(case, exit, &evidence.delivered)? {
                targets.push(target);
            }
            completed.push(case);
            batch.check_inventory(&completed)?;
            self.check_retained()?;
            for target in &targets {
                target.check_retained()?;
            }
        }
        if completed != FixedPathCase::ALL || targets.len() != 4 {
            return Err("fixed physical acceptance did not complete exact catalog".into());
        }
        Ok(targets)
    }
}

#[path = "mini_path_target_smoke.rs"]
mod target_smoke;

/// A sealed, single-case authorization borrowed only from the complete
/// preflight and its private directory. No caller-supplied path, data,
/// executable or arguments can be injected through this interface.
pub(crate) struct FixedCompilerLaunch<'a> {
    preflight: &'a FixedModelPreflight,
    batch: &'a FixedBatch,
    prior: &'a [FixedPathCase],
    case: FixedPathCase,
}
impl FixedCompilerLaunch<'_> {
    pub(crate) fn authorize<'a>(
        &'a self,
        compiler: &crate::buffer_link::path_pair_link::PrivatePathLink,
    ) -> Result<(&'a File, [&'static str; 2]), String> {
        if !std::ptr::eq(&self.preflight.compiler, compiler)
            || FixedPathCase::ALL.get(self.prior.len()) != Some(&self.case)
        {
            return Err("fixed launch authorization does not bind this image/case".into());
        }
        self.preflight.check_retained()?;
        self.batch.check_inventory(self.prior)?;
        self.batch.check_before_case(self.case)?;
        let spec = self.case.spec();
        Ok((&self.batch.dir_handle, [spec.input, spec.output]))
    }
}

#[test]
fn private_fixed_mini_file_all_cases_same_image_preflight_no_launch() {
    let preflight = FixedModelPreflight::prepare().expect("exact fixed path preflight");
    preflight.check_retained().unwrap();
}

#[test]
#[ignore = "requires separate explicit approval for fixed compiler process; never launches targets"]
fn private_fixed_mini_compiler_process_six_cases_only() {
    assert_eq!(
        std::env::var("RABLE_FIXED_MINI_COMPILER_ACCEPTANCE").as_deref(),
        Ok("approved-fixed-six-cases"),
        "physical compiler test requires separate explicit opt-in"
    );
    let preflight = FixedModelPreflight::prepare().expect("exact fixed path preflight");
    preflight
        .run_fixed_physical()
        .expect("fixed physical compiler acceptance");
}
