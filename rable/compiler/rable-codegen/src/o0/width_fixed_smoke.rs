//! Fixed private all-width O0 smoke. Normal tests verify and retain data only.
//! The separately ignored test requires explicit opt-in and never launches
//! a baseline image, caller-supplied source, path, arguments or executable.
use super::{
    Text, image,
    width_emit::{WidthEmission, emit_width},
    width_validate,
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

// A fixed twenty-case subset of the existing independently validated width sources
// full values, not generated programs or a new caller-driven catalog.
static CASES: [(&str, &str, Value); 20] = [
    (
        "i8-min",
        "#[verified] #[total] fn main()->i8 ensures{result==-128}{return -128;}",
        Value::I8(i8::MIN),
    ),
    (
        "i16-min",
        "#[verified] #[total] fn main()->i16 ensures{result==-32768}{return -32768;}",
        Value::I16(i16::MIN),
    ),
    (
        "i32-min",
        "#[verified] #[total] fn main()->i32 ensures{result==-2147483648}{return -2147483648;}",
        Value::I32(i32::MIN),
    ),
    (
        "i64-min",
        "#[verified] #[total] fn main()->i64 ensures{result==-9223372036854775808}{return -9223372036854775808;}",
        Value::I64(i64::MIN),
    ),
    (
        "u8-max",
        "#[verified] #[total] fn main()->u8 ensures{result==255}{return 255;}",
        Value::U8(u8::MAX),
    ),
    (
        "u16-max",
        "#[verified] #[total] fn main()->u16 ensures{result==65535}{return 65535;}",
        Value::U16(u16::MAX),
    ),
    (
        "u32-max",
        "#[verified] #[total] fn main()->u32 ensures{result==4294967295}{return 4294967295;}",
        Value::U32(u32::MAX),
    ),
    (
        "u64-max",
        "#[verified] #[total] fn main()->u64 ensures{result==18446744073709551615}{return 18446744073709551615;}",
        Value::U64(u64::MAX),
    ),
    (
        "true",
        "#[verified] #[total] fn main()->bool ensures{result==true}{return true;}",
        Value::Bool(true),
    ),
    (
        "false",
        "#[verified] #[total] fn main()->bool ensures{result==false}{return false;}",
        Value::Bool(false),
    ),
    (
        "signed-shift",
        "#[verified] #[total] fn main()->i8 ensures{result==-4}{let a:i8=-8;let c:u64=1;return a>>c;}",
        Value::I8(-4),
    ),
    (
        "finite-shift",
        "#[verified] #[total] fn main()->u8 ensures{result==0}{let a:u8=128;let c:u64=1;return a<<c;}",
        Value::U8(0),
    ),
    (
        "wide-shift",
        "#[verified] #[total] fn main()->i64 ensures{result==-1}{let a:i64=-9223372036854775808;let c:u64=63;return a>>c;}",
        Value::I64(-1),
    ),
    (
        "signed-div",
        "#[verified] #[total] fn main()->i16 ensures{result==-2}{let a:i16=-7;let b:i16=3;return a/b;}",
        Value::I16(-2),
    ),
    (
        "signed-rem",
        "#[verified] #[total] fn main()->i32 ensures{result==-1}{let a:i32=-7;let b:i32=3;return a%b;}",
        Value::I32(-1),
    ),
    (
        "unsigned-div",
        "#[verified] #[total] fn main()->u64 ensures{result==6148914691236517205}{let a:u64=18446744073709551615;let b:u64=3;return a/b;}",
        Value::U64(6148914691236517205),
    ),
    (
        "unsigned-narrow",
        "#[verified] #[total] fn main()->u8 ensures{result==255}{let a:i16=255;return cast::<u8>(a);}",
        Value::U8(255),
    ),
    (
        "signed-narrow",
        "#[verified] #[total] fn main()->i8 ensures{result==-128}{let a:i16=-128;return cast::<i8>(a);}",
        Value::I8(-128),
    ),
    (
        "signed-widen",
        "#[verified] #[total] fn main()->i16 ensures{result==-1}{let a:i8=0;let b:i8=~a;return cast::<i16>(b);}",
        Value::I16(-1),
    ),
    (
        "negation",
        "#[verified] #[total] fn main()->i8 ensures{result==127}{let a:i8=-127;return -a;}",
        Value::I8(127),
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
    emission: WidthEmission,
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
        let rebuilt = emit_width(&self.proof)?;
        if rebuilt.bytes != self.emission.bytes
            || rebuilt.frame_bytes != self.emission.frame_bytes
            || rebuilt.block_offsets != self.emission.block_offsets
            || rebuilt.check_sites != self.emission.check_sites
            || rebuilt.guards != self.emission.guards
            || rebuilt.trap_offset != self.emission.trap_offset
            || rebuilt.result != self.emission.result
            || image(&Text::new(rebuilt.bytes, 0)?)? != self.candidate
        {
            return Err("fixed width retained source/emission identity differs".into());
        }
        let actual =
            width_validate::validate_emission(&self.proof, &self.candidate, &self.emission)?;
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
    // All twenty source/baseline/actual model checks complete before any O0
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
        let emission = emit_width(&proof)?;
        let candidate = image(&Text::new(emission.bytes.clone(), 0)?)?;
        let observation = width_validate::validate_emission(&proof, &candidate, &emission)?;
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
            .prefix("rable-fixed-o0-width-")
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
fn fixed_width_complete_retained_data_preflight_no_launch() {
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
#[ignore = "requires separate explicit approval for twenty fixed original width O0 processes"]
fn fixed_original_o0_twenty_width_cases_only() {
    assert_eq!(
        std::env::var("RABLE_FIXED_OWN_O0_WIDTH_ACCEPTANCE").as_deref(),
        Ok("approved-fixed-twenty-width"),
        "physical O0 test requires explicit opt-in"
    );
    let batch = Batch::stage().expect("all original O0 cases must pass independent preflight");
    let mut statuses = Vec::new();
    for original in &batch.originals {
        statuses.push(run_original_once(&batch, original).expect("fixed original O0 process"));
    }
    assert_eq!(
        statuses,
        [
            128, 0, 0, 0, 255, 255, 255, 255, 1, 0, 252, 0, 255, 254, 255, 85, 255, 128, 255, 127
        ]
    );
    batch.check().unwrap();
    eprintln!("fixed original O0 width Linux exit bytes: {statuses:?}");
}
