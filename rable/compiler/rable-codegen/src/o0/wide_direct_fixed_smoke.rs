//! Fixed private wide-direct O0 smoke. Normal tests verify and retain data only.
//! The separately ignored test requires explicit opt-in and never launches
//! a baseline image, caller-supplied source, path, arguments or executable.
use super::{
    Text, image,
    wide_direct::{WideDirectEmission, emit_wide_direct},
    wide_validate,
};
use rable_logic::VerifiedProgram;
use rable_semantics::{
    ElfObservation, O0MachineObservation, Outcome, Value, compare_model_return, execute,
    model_linux_elf,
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

// Exact six finite-width direct-call sources from the independent actual validator.
static CASES: [(&str, &str, Value); 6] = [
    (
        "id",
        "#[verified] #[total] fn identity(x:i8, yes:bool, other:u16)->i8 ensures{result==x}{return x;} #[verified] #[total] fn main()->i8 ensures{result==-1}{let x:i8=-1;let u:u16=65535;return identity(x,true,u);}",
        Value::I8(-1),
    ),
    (
        "shift",
        "#[verified] #[total] fn shift(x:i8)->i8 ensures{result==x>>1}{let c:u64=1;return x>>c;} #[verified] #[total] fn helper(x:i8)->i8 ensures{result==x>>1}{return shift(x);} #[verified] #[total] fn main()->i8 ensures{result==-4}{let x:i8=-8;return helper(x);}",
        Value::I8(-4),
    ),
    (
        "six",
        "#[verified] #[total] fn select(a:i8,b:i16,c:i32,d:i64,e:u8,f:u32)->i64 ensures{result==d}{return d;} #[verified] #[total] fn main()->i64 ensures{result==-9223372036854775808}{return select(-128,-32768,-2147483648,-9223372036854775808,255,4294967295);}",
        Value::I64(i64::MIN),
    ),
    (
        "div",
        "#[verified] #[total] fn divide(x:i16)->i16 ensures{x != -7 || result == -2}{let d:i16=3;return x/d;} #[verified] #[total] fn main()->i16 ensures{result==-2}{return divide(-7);}",
        Value::I16(-2),
    ),
    (
        "repeat",
        "#[verified] #[total] fn ident(x:u16)->u16 ensures{result==x}{return x;} #[verified] #[total] fn main()->u16 ensures{result==65535}{let x:u16=ident(255);return ident(65535);}",
        Value::U16(u16::MAX),
    ),
    (
        "same",
        "#[verified] #[total] fn a(x:i8)->u64 ensures{result==42}{return 42;} #[verified] #[total] fn b(x:i8)->u64 ensures{result==42}{return 42;} #[verified] #[total] fn main()->u64 ensures{result==42}{let x:u64=a(-1);return b(-1);}",
        Value::U64(42),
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
    emission: WideDirectEmission,
    candidate: Vec<u8>,
    observation: O0MachineObservation,
    baseline: ElfObservation,
}
impl Evidence {
    fn expected(&self) -> Result<u8, String> {
        let (_, _, ref expected) = CASES[self.case];
        let original = execute(self.proof.program(), "main", &[], FUEL);
        if original != Outcome::Returned(expected.clone()) {
            return Err("fixed O0 source result differs".into());
        }
        let rebuilt = emit_wide_direct(&self.proof)?;
        if rebuilt != self.emission || image(&Text::new(rebuilt.bytes, 0)?)? != self.candidate {
            return Err("wide-direct exact source/emission identity differs".into());
        }
        let actual =
            wide_validate::validate_emission(&self.proof, &self.candidate, &self.emission)?;
        compare_model_return(&original, &actual.elf)?;
        compare_model_return(&original, &self.baseline)?;
        if actual != self.observation
            || actual.elf.exit != actual.elf.exit_arg as u8
            || self.baseline.exit != actual.elf.exit
        {
            return Err("fixed O0 retained independent evidence differs".into());
        }
        Ok(actual.elf.exit)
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
    // All six original source/ordered-call/baseline/actual checks before any O0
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
        let emission = emit_wide_direct(&proof)?;
        let candidate = image(&Text::new(emission.bytes.clone(), 0)?)?;
        let observation = wide_validate::validate_emission(&proof, &candidate, &emission)?;
        compare_model_return(&original, &observation.elf)?;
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
            .prefix("rable-fixed-o0-wide-direct-")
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
fn fixed_wide_direct_complete_retained_data_preflight_no_launch() {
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
#[ignore = "requires separate explicit approval for six fixed original wide-direct O0 processes"]
fn fixed_original_o0_six_wide_direct_cases_only() {
    assert_eq!(
        std::env::var("RABLE_FIXED_OWN_O0_WIDE_DIRECT_ACCEPTANCE").as_deref(),
        Ok("approved-fixed-six-wide-direct"),
        "physical O0 test requires explicit opt-in"
    );
    let batch = Batch::stage().expect("all original O0 cases must pass independent preflight");
    let mut statuses = Vec::new();
    for original in &batch.originals {
        statuses.push(run_original_once(&batch, original).expect("fixed original O0 process"));
    }
    assert_eq!(statuses, [255, 252, 0, 254, 255, 42]);
    batch.check().unwrap();
    eprintln!("fixed original O0 wide-direct Linux exit bytes: {statuses:?}");
}
