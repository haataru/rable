//! Fixed private dynamic Copy O0 smoke. Normal tests verify and retain data only.
//! The separately ignored test requires explicit opt-in and never launches
//! a baseline image, caller-supplied source, path, arguments or executable.
use super::{
    Text,
    copy_emit::dynamic::{DynamicEmission, emit_dynamic_copy},
    copy_validate::dynamic as dynamic_validate,
    image,
    width::same_emission,
};
use rable_logic::VerifiedProgram;
use rable_semantics::{
    ElfObservation, Outcome, Value, compare_model_return, execute, model_linux_elf,
};
use std::collections::BTreeSet;
use std::fs::{self, File, OpenOptions};
use std::io::{Read, Write};
use std::os::fd::AsRawFd;
use std::os::unix::fs::{FileExt, MetadataExt, OpenOptionsExt, PermissionsExt};
use std::os::unix::process::CommandExt;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

const FUEL: u64 = 100_000;
const O_NOFOLLOW: i32 = 0o400000;
const O_DIRECTORY: i32 = 0o200000;

// Exact five dynamic Copy source cases from the independent actual validator.
static CASES: [(&str, &str, Value); 5] = [
    (
        "array",
        "#[verified] #[total] fn main()->u16 ensures{result==42}{let mut a:[u16;3]=[7,9,42];let i:u64=1;let j:u64=2;a[i]=a[j];return a[i];}",
        Value::U16(42),
    ),
    (
        "record",
        "struct Cell{x:u16,valid:bool} struct State{cells:[Cell;2],tag:u8} #[verified] #[total] fn main()->u16 ensures{result==42}{let mut s:State=new State{cells:[new Cell{x:7,valid:false},new Cell{x:42,valid:true}],tag:1};let i:i64=0;let j:i64=1;s.cells[i]=s.cells[j];return s.cells[i].x;}",
        Value::U16(42),
    ),
    (
        "same",
        "#[verified] #[total] fn main()->u64 ensures{result==42}{let a:[u64;3]=[7,7,9];let i:u64=1;let x:u64=a[i];return 42;}",
        Value::U64(42),
    ),
    (
        "signed",
        "#[verified] #[total] fn main()->i16 ensures{result==-32768}{let a:[i16;2]=[7,-32768];let i:i64=1;return a[i];}",
        Value::I16(i16::MIN),
    ),
    (
        "empty",
        "struct Cell{x:u16,empty:[u8;0]} #[verified] #[total] fn main()->u64 ensures{result==0}{let a:[Cell;2]=[new Cell{x:7,empty:[]},new Cell{x:42,empty:[]}];let i:u64=1;let cell:Cell=a[i];let z:[u8;0]=cell.empty;return z.len();}",
        Value::U64(0),
    ),
];

fn io(e: std::io::Error) -> String {
    e.to_string()
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Identity {
    dev: u64,
    ino: u64,
    uid: u32,
    mode: u32,
    len: u64,
    links: u64,
}
impl Identity {
    fn of(meta: &fs::Metadata) -> Self {
        Self {
            dev: meta.dev(),
            ino: meta.ino(),
            uid: meta.uid(),
            mode: meta.mode(),
            len: meta.len(),
            links: meta.nlink(),
        }
    }
    fn mode(self, mode: u32) -> Self {
        Self {
            mode: (self.mode & !0o7777) | mode,
            ..self
        }
    }
}

fn exact_bytes(file: &File, want: &[u8], identity: Identity) -> Result<(), String> {
    if identity.len != want.len() as u64 || Identity::of(&file.metadata().map_err(io)?) != identity
    {
        return Err("fixed O0 held identity/extent differs".into());
    }
    let mut actual = vec![0; want.len()];
    file.read_exact_at(&mut actual, 0).map_err(io)?;
    if actual != want || Identity::of(&file.metadata().map_err(io)?) != identity {
        return Err("fixed O0 held bytes/identity changed".into());
    }
    Ok(())
}

struct Evidence {
    case: usize,
    proof: VerifiedProgram,
    emission: DynamicEmission,
    candidate: Vec<u8>,
    observation: ElfObservation,
    baseline: ElfObservation,
}
impl Evidence {
    fn expected(&self) -> Result<u8, String> {
        let (_, _, ref expected) = CASES[self.case];
        let original = execute(self.proof.program(), "main", &[], FUEL);
        if original != Outcome::Returned(expected.clone()) {
            return Err("fixed O0 source result differs".into());
        }
        let rebuilt = emit_dynamic_copy(&self.proof)?;
        if !same_emission(&rebuilt.core, &self.emission.core)
            || rebuilt.local_words != self.emission.local_words
            || rebuilt.stage_words != self.emission.stage_words
            || rebuilt.scalar_words != self.emission.scalar_words
            || rebuilt.static_stages != self.emission.static_stages
            || rebuilt.dynamic_stages != self.emission.dynamic_stages
            || image(&Text::new(rebuilt.core.bytes, 0)?)? != self.candidate
        {
            return Err("dynamic Copy exact source/emission identity differs".into());
        }
        let actual =
            dynamic_validate::validate_emission(&self.proof, &self.candidate, &self.emission)?;
        compare_model_return(&original, &actual)?;
        compare_model_return(&original, &self.baseline)?;
        if actual != self.observation
            || actual.exit != actual.exit_arg as u8
            || self.baseline.exit != actual.exit
        {
            return Err("fixed O0 retained independent evidence differs".into());
        }
        Ok(actual.exit)
    }
}

fn modeled_baseline(proof: &VerifiedProgram) -> Result<ElfObservation, String> {
    let dir = tempfile::Builder::new()
        .permissions(fs::Permissions::from_mode(0o700))
        .tempdir()
        .map_err(io)?;
    let path = dir.path().join("baseline-data");
    crate::emit_elf(proof, &path)?;
    fs::set_permissions(&path, fs::Permissions::from_mode(0o400)).map_err(io)?;
    let file = OpenOptions::new()
        .read(true)
        .custom_flags(O_NOFOLLOW)
        .open(&path)
        .map_err(io)?;
    let meta = file.metadata().map_err(io)?;
    let identity = Identity::of(&meta);
    if !meta.is_file()
        || identity.links != 1
        || identity.mode & 0o7777 != 0o400
        || identity.len > 16 * 1024 * 1024
    {
        return Err("fixed baseline not immutable data".into());
    }
    let bytes = fs::read(&path).map_err(io)?;
    exact_bytes(&file, &bytes, identity)?;
    if Identity::of(&fs::symlink_metadata(&path).map_err(io)?) != identity {
        return Err("fixed baseline path identity differs".into());
    }
    let o = model_linux_elf(&bytes, FUEL)?;
    exact_bytes(&file, &bytes, identity)?;
    if Identity::of(&fs::symlink_metadata(&path).map_err(io)?) != identity {
        return Err("fixed baseline pathname changed".into());
    }
    Ok(o)
}

fn preflight() -> Result<Vec<Evidence>, String> {
    // All five original source/selected-lane/baseline/actual checks before any O0
    // output file receives executable permission (or even exists).
    let mut out = Vec::new();
    for (case, (_, src, want)) in CASES.iter().enumerate() {
        let ast =
            rable_syntax::parse(src).map_err(|why| format!("fixed O0 parse {case}: {why:?}"))?;
        let mir = rable_mir::lower(&ast).map_err(|why| format!("fixed O0 MIR {case}: {why:?}"))?;
        let report = rable_logic::verify(&mir);
        let proof = report
            .verified
            .ok_or_else(|| format!("fixed O0 proof {case}: {:?}", report.findings))?;
        let original = execute(proof.program(), "main", &[], FUEL);
        if original != Outcome::Returned(want.clone()) {
            return Err("fixed O0 source oracle differs".into());
        }
        let emission = emit_dynamic_copy(&proof)?;
        let candidate = image(&Text::new(emission.core.bytes.clone(), 0)?)?;
        let observation = dynamic_validate::validate_emission(&proof, &candidate, &emission)?;
        compare_model_return(&original, &observation)?;
        let baseline = modeled_baseline(&proof)?;
        compare_model_return(&original, &baseline)?;
        let e = Evidence {
            case,
            proof,
            emission,
            candidate,
            observation,
            baseline,
        };
        e.expected()?;
        out.push(e);
    }
    if out.len() != CASES.len() {
        return Err("fixed O0 incomplete preflight".into());
    }
    Ok(out)
}

struct Original {
    path: PathBuf,
    file: File,
    identity: Identity,
    evidence: Evidence,
}
impl Original {
    fn check(&self, mode: u32) -> Result<(), String> {
        if self.identity.mode & 0o7777 != 0o400 || !matches!(mode, 0o400 | 0o500) {
            return Err("fixed O0 invalid permission transition".into());
        }
        let expected = self.identity.mode(mode);
        let want = self.evidence.candidate.as_slice();
        self.evidence.expected()?;
        let path_check = || -> Result<(), String> {
            let named = fs::symlink_metadata(&self.path).map_err(io)?;
            if !named.is_file() || Identity::of(&named) != expected {
                return Err("fixed O0 named inode differs".into());
            }
            Ok(())
        };
        path_check()?;
        let named = OpenOptions::new()
            .read(true)
            .custom_flags(O_NOFOLLOW)
            .open(&self.path)
            .map_err(io)?;
        exact_bytes(&self.file, want, expected)?;
        exact_bytes(&named, want, expected)?;
        path_check()
    }
}

struct Batch {
    dir: tempfile::TempDir,
    handle: File,
    identity: Identity,
    originals: Vec<Original>,
}
impl Batch {
    fn stage() -> Result<Self, String> {
        let all = preflight()?;
        let dir = tempfile::Builder::new()
            .prefix("rable-fixed-o0-dynamic-copy-")
            .permissions(fs::Permissions::from_mode(0o700))
            .tempdir()
            .map_err(io)?;
        let handle = OpenOptions::new()
            .read(true)
            .custom_flags(O_NOFOLLOW | O_DIRECTORY)
            .open(dir.path())
            .map_err(io)?;
        let uid = handle.metadata().map_err(io)?.uid();
        let mut originals = Vec::new();
        for evidence in all {
            let path = dir.path().join(CASES[evidence.case].0);
            let mut writer = OpenOptions::new()
                .write(true)
                .create_new(true)
                .mode(0o600)
                .custom_flags(O_NOFOLLOW)
                .open(&path)
                .map_err(io)?;
            writer
                .write_all(evidence.candidate.as_slice())
                .map_err(io)?;
            writer
                .set_permissions(fs::Permissions::from_mode(0o400))
                .map_err(io)?;
            let identity = Identity::of(&writer.metadata().map_err(io)?);
            drop(writer);
            let file = OpenOptions::new()
                .read(true)
                .custom_flags(O_NOFOLLOW)
                .open(&path)
                .map_err(io)?;
            if identity.uid != uid || identity.links != 1 || identity.mode & 0o7777 != 0o400 {
                return Err("fixed original O0 inode not private".into());
            }
            originals.push(Original {
                path,
                file,
                identity,
                evidence,
            });
        }
        let identity = Identity::of(&handle.metadata().map_err(io)?);
        let batch = Self {
            dir,
            handle,
            identity,
            originals,
        };
        batch.check()?;
        Ok(batch)
    }
    fn check_directory(&self) -> Result<(), String> {
        let named = fs::symlink_metadata(self.dir.path()).map_err(io)?;
        if !named.is_dir()
            || self.identity.mode & 0o7777 != 0o700
            || Identity::of(&named) != self.identity
            || Identity::of(&self.handle.metadata().map_err(io)?) != self.identity
        {
            return Err("fixed O0 private directory identity changed".into());
        }
        Ok(())
    }
    fn check(&self) -> Result<(), String> {
        self.check_directory()?;
        if self.originals.len() != CASES.len() {
            return Err("fixed O0 full catalog absent".into());
        }
        let actual = fs::read_dir(self.dir.path())
            .map_err(io)?
            .map(|e| e.map(|e| e.file_name()))
            .collect::<Result<BTreeSet<_>, _>>()
            .map_err(io)?;
        let want = CASES
            .iter()
            .map(|(name, _, _)| std::ffi::OsString::from(*name))
            .collect::<BTreeSet<_>>();
        if actual != want {
            return Err("fixed O0 unexpected directory entry".into());
        }
        let mut ids = BTreeSet::new();
        for (i, o) in self.originals.iter().enumerate() {
            if i != o.evidence.case || !ids.insert((o.identity.dev, o.identity.ino)) {
                return Err("fixed O0 original identity/order differs".into());
            }
            o.check(0o400)?;
        }
        self.check_directory()
    }
}

// The sole physical path is invoked below only by the separately ignored
// fixed-case test. No executable pathname or argv can be supplied by callers.
fn retained_child(batch: &Batch, original: &Original) -> Result<u8, String> {
    batch.check_directory()?;
    original.check(0o500)?;
    let fd = original.file.as_raw_fd();
    let cwd = batch.handle.as_raw_fd();
    if fd < 3 || cwd < 3 || fd == cwd {
        return Err("fixed O0 inherited fd geometry differs".into());
    }
    #[repr(C)]
    struct Limit {
        current: u64,
        maximum: u64,
    }
    unsafe extern "C" {
        fn setrlimit(resource: i32, limit: *const Limit) -> i32;
        fn fcntl(fd: i32, cmd: i32, ...) -> i32;
        fn fchdir(fd: i32) -> i32;
        fn umask(mask: u32) -> u32;
    }
    let mut child = Command::new(format!("/proc/self/fd/{fd}"));
    child
        .env_clear()
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    // SAFETY: Linux x86-64 ABI, child-only async-signal-safe calls. The held
    // file was reopened read-only, bound to the exact original O0 bytes and
    // its original private directory; FD_CLOEXEC is cleared only in child.
    unsafe {
        child.pre_exec(move || {
            for (resource, bound) in [(0, 1), (1, 0), (4, 0), (9, 64 * 1024 * 1024)] {
                let limit = Limit {
                    current: bound,
                    maximum: bound,
                };
                if setrlimit(resource, &limit) != 0 {
                    return Err(std::io::Error::last_os_error());
                }
            }
            umask(0o077);
            if fchdir(cwd) != 0 || fcntl(fd, 2, 0i32) != 0 {
                return Err(std::io::Error::last_os_error());
            }
            Ok(())
        });
    }
    let mut process = child.spawn().map_err(io)?;
    let deadline = Instant::now() + Duration::from_secs(5);
    let status = loop {
        if Instant::now() >= deadline {
            let _ = process.kill();
            process.wait().map_err(io)?;
            return Err("fixed O0 child deadline exceeded".into());
        }
        match process.try_wait() {
            Ok(Some(s)) => {
                break s
                    .code()
                    .and_then(|n| u8::try_from(n).ok())
                    .ok_or("fixed O0 child did not exit normally")?;
            }
            Ok(None) => std::thread::sleep(Duration::from_millis(5)),
            Err(e) => {
                let _ = process.kill();
                process.wait().map_err(io)?;
                return Err(io(e));
            }
        }
    };
    let mut byte = [0u8; 1];
    if process
        .stdout
        .take()
        .ok_or("fixed O0 stdout absent")?
        .read(&mut byte)
        .map_err(io)?
        != 0
        || process
            .stderr
            .take()
            .ok_or("fixed O0 stderr absent")?
            .read(&mut byte)
            .map_err(io)?
            != 0
    {
        return Err("fixed O0 unexpectedly wrote stdout/stderr".into());
    }
    batch.check_directory()?;
    original.check(0o500)?;
    Ok(status)
}

fn run_original_once(batch: &Batch, original: &Original) -> Result<u8, String> {
    batch.check()?;
    let expected = original.evidence.expected()?;
    struct Refreeze<'a>(&'a File);
    impl Drop for Refreeze<'_> {
        fn drop(&mut self) {
            let _ = self.0.set_permissions(fs::Permissions::from_mode(0o400));
        }
    }
    let guard = Refreeze(&original.file);
    original
        .file
        .set_permissions(fs::Permissions::from_mode(0o500))
        .map_err(io)?;
    let result = retained_child(batch, original).and_then(|got| {
        if got == expected {
            Ok(got)
        } else {
            Err("fixed O0 physical low status differs".into())
        }
    });
    original
        .file
        .set_permissions(fs::Permissions::from_mode(0o400))
        .map_err(io)?;
    drop(guard);
    batch.check()?;
    result
}

#[test]
fn fixed_dynamic_copy_complete_retained_data_preflight_no_launch() {
    let batch = Batch::stage().unwrap();
    batch.check().unwrap();
    let first = &batch.originals[0];
    assert!(first.check(0o500).is_err());
    // Same-size content tamper in the private data fixture. The checker must
    // reject even after the original inode and 0400 mode are restored.
    let want = first.evidence.candidate.as_slice();
    let mut changed = want.to_vec();
    changed[0] ^= 1;
    fs::set_permissions(&first.path, fs::Permissions::from_mode(0o600)).unwrap();
    fs::write(&first.path, &changed).unwrap();
    fs::set_permissions(&first.path, fs::Permissions::from_mode(0o400)).unwrap();
    assert!(first.check(0o400).is_err());
    fs::set_permissions(&first.path, fs::Permissions::from_mode(0o600)).unwrap();
    fs::write(&first.path, want).unwrap();
    fs::set_permissions(&first.path, fs::Permissions::from_mode(0o400)).unwrap();
    batch.check().unwrap();

    // A replacement file with identical bytes/mode still isn't the retained
    // original inode. Both names belong to this fresh private fixture.
    let backup = batch.dir.path().join("original-held");
    fs::rename(&first.path, &backup).unwrap();
    let mut replacement = OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(&first.path)
        .unwrap();
    replacement.write_all(want).unwrap();
    replacement
        .set_permissions(fs::Permissions::from_mode(0o400))
        .unwrap();
    drop(replacement);
    assert!(first.check(0o400).is_err());
    fs::remove_file(&first.path).unwrap();
    fs::rename(backup, &first.path).unwrap();
    batch.check().unwrap();
    // Negative alias test on the retained first inode, without enabling execution.
    fs::hard_link(&first.path, batch.dir.path().join("alias")).unwrap();
    assert!(first.check(0o400).is_err());
    assert!(batch.check().is_err());
}

#[test]
#[ignore = "requires separate explicit approval for five fixed original dynamic Copy O0 processes"]
fn fixed_original_o0_five_dynamic_copy_cases_only() {
    assert_eq!(
        std::env::var("RABLE_FIXED_OWN_O0_DYNAMIC_COPY_ACCEPTANCE").as_deref(),
        Ok("approved-fixed-five-dynamic-copy"),
        "physical O0 test requires explicit opt-in"
    );
    let batch = Batch::stage().expect("all original O0 cases must pass independent preflight");
    let mut statuses = Vec::new();
    for original in &batch.originals {
        statuses.push(run_original_once(&batch, original).expect("fixed original O0 process"));
    }
    assert_eq!(statuses, [42, 42, 42, 0, 0]);
    batch.check().unwrap();
    eprintln!("fixed original O0 dynamic Copy Linux exit bytes: {statuses:?}");
}
