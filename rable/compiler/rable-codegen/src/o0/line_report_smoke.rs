// Fixed opt-in physical line-report smoke only. Real input files are created
// exclusively in private tempdirs from eight original finite corpus rows
// plus one fixed stdout-error case;
// no arbitrary program, pathname, arguments or launch path enters.
use super::{checked, proof};
use crate::o0::{
    line_callback_plan::{Source, prepare},
    line_exit_linked::schedule,
    line_report_linked::FUEL,
};
use rable_semantics::{
    ReportWriteCompletion, ReportWriteReply, Stdin, bounded_line_reference::ReadOutcome,
    model_linux_pure_line_report_elf,
};
use std::{
    fs::{self, File, OpenOptions},
    io::{Read, Seek, Write},
    os::{
        fd::AsRawFd,
        unix::{
            fs::{FileExt, MetadataExt, OpenOptionsExt, PermissionsExt},
            process::CommandExt,
        },
    },
    path::PathBuf,
    process::{Command, Stdio},
    time::{Duration, Instant},
};
const O_NOFOLLOW: i32 = 0o400000;
const O_DIRECTORY: i32 = 0o200000;
const CASES: [&str; 8] = [
    "\teof",                                   // empty EOF
    "0a\teof",                                 // empty LF
    "3931203932\teof",                         // partial EOF
    "39312039320a6e657874\teof",               // LF then unread suffix
    "3100320a\teof",                           // embedded NUL
    "31ff\teof",                               // non-UTF8 byte
    "2020202020202020202020202020202020\teof", // overflow
    "313233343536373841424344454647480a\teof", // full 16-octet LF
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
    fn of(m: &fs::Metadata) -> Self {
        Self {
            dev: m.dev(),
            ino: m.ino(),
            uid: m.uid(),
            mode: m.mode(),
            len: m.len(),
            links: m.nlink(),
        }
    }
    fn mode(self, mode: u32) -> Self {
        Self {
            mode: (self.mode & !0o7777) | mode,
            ..self
        }
    }
}
struct Fixed {
    dir: tempfile::TempDir,
    cwd: File,
    identity: Identity,
    path: PathBuf,
    file: File,
    bytes: Vec<u8>,
}
impl Fixed {
    fn stage(bytes: Vec<u8>) -> Result<Self, String> {
        let dir = tempfile::Builder::new()
            .prefix("rable-fixed-own-line-report-")
            .permissions(fs::Permissions::from_mode(0o700))
            .tempdir()
            .map_err(io)?;
        let cwd = OpenOptions::new()
            .read(true)
            .custom_flags(O_NOFOLLOW | O_DIRECTORY)
            .open(dir.path())
            .map_err(io)?;
        let path = dir.path().join("candidate");
        let mut writer = OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o600)
            .custom_flags(O_NOFOLLOW)
            .open(&path)
            .map_err(io)?;
        writer.write_all(&bytes).map_err(io)?;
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
        if identity.uid != cwd.metadata().map_err(io)?.uid()
            || identity.links != 1
            || identity.mode & 0o7777 != 0o400
            || bytes.len() > 16 * 1024 * 1024
        {
            return Err("fixed report candidate not private data".into());
        }
        let s = Self {
            dir,
            cwd,
            identity,
            path,
            file,
            bytes,
        };
        s.check(0o400)?;
        Ok(s)
    }
    fn check(&self, mode: u32) -> Result<(), String> {
        let d = self.cwd.metadata().map_err(io)?;
        if !d.is_dir()
            || d.mode() & 0o7777 != 0o700
            || Identity::of(&fs::symlink_metadata(self.dir.path()).map_err(io)?) != Identity::of(&d)
        {
            return Err("fixed report private directory changed".into());
        }
        let expected = self.identity.mode(mode);
        let named = fs::symlink_metadata(&self.path).map_err(io)?;
        if !named.is_file()
            || Identity::of(&named) != expected
            || Identity::of(&self.file.metadata().map_err(io)?) != expected
            || expected.len != self.bytes.len() as u64
        {
            return Err("fixed report retained inode differs".into());
        }
        let mut actual = vec![0; self.bytes.len()];
        self.file.read_exact_at(&mut actual, 0).map_err(io)?;
        if actual != self.bytes
            || Identity::of(&self.file.metadata().map_err(io)?) != expected
            || Identity::of(&fs::symlink_metadata(&self.path).map_err(io)?) != expected
        {
            return Err("fixed report retained bytes differ".into());
        }
        Ok(())
    }
}
#[derive(Debug)]
struct Expected {
    data: Vec<u8>,
    status: u8,
    consumed: u64,
    stdout: Vec<u8>,
    stdout_error: bool,
}
fn fixed_schedules(bytes: &[u8]) -> Vec<Expected> {
    let original = include_str!("../line_schedules.tsv");
    let proof = proof();
    let source = prepare(Source::Report(&proof)).unwrap();
    // Eight ordinary original inputs. Only the nonempty partial EOF row is
    // repeated with a private read-only stdout, yielding EBADF on first write.
    CASES
        .iter()
        .map(|row| (*row, false))
        .chain([(CASES[2], true)])
        .map(|(row, stdout_error)| {
            assert!(original.lines().any(|r| r == row));
            let replies = schedule(row).unwrap();
            let [data @ .., ReadOutcome::Eof] = replies.as_slice() else {
                panic!("fixed original regular input EOF schedule differs")
            };
            let data = data
                .iter()
                .map(|r| match r {
                    ReadOutcome::Byte(n) => *n,
                    _ => panic!("fixed original input contains nonbyte reply"),
                })
                .collect::<Vec<_>>();
            assert!(data.len() <= 32);
            let reads = data
                .iter()
                .copied()
                .map(Stdin::Byte)
                .chain([Stdin::Eof])
                .collect::<Vec<_>>();
            let expected = source.observe(&replies).unwrap();
            let (writes, stdout, status, completion) = if stdout_error {
                assert!(!expected.target.is_empty());
                (
                    vec![ReportWriteReply::Error],
                    Vec::new(),
                    rable_logic::REPORT_WRITE_FAILED,
                    ReportWriteCompletion::WriteError,
                )
            } else {
                (
                    vec![ReportWriteReply::Success; expected.target.len()],
                    expected.target.clone(),
                    u8::try_from(expected.fields[3]).unwrap(),
                    ReportWriteCompletion::Complete,
                )
            };
            let m = model_linux_pure_line_report_elf(bytes, FUEL, &reads, &writes).unwrap();
            let consumed = m
                .stream
                .reads
                .iter()
                .filter(|r| matches!(r, Stdin::Byte(_)))
                .count() as u64;
            assert_eq!(m.accepted_bytes(), stdout);
            assert_eq!(m.stream.elf.exit, status);
            assert_eq!(m.stream.elf.exit_arg, u64::from(status));
            assert_eq!(m.completion, completion);
            assert_eq!(
                consumed,
                u64::from(expected.input.attempts)
                    - u64::from(matches!(m.stream.reads.last(), Some(Stdin::Eof)))
            );
            Expected {
                data,
                status,
                consumed,
                stdout,
                stdout_error,
            }
        })
        .collect()
}
fn preflight() -> (Fixed, Vec<Expected>) {
    // All 353 raw gates and all 2,271 original linked model schedules,
    // including the exact rejection/tamper challenges, complete first.
    let bytes = checked();
    let expected = fixed_schedules(&bytes);
    (Fixed::stage(bytes).unwrap(), expected)
}
struct Refreeze<'a>(&'a File);
impl Drop for Refreeze<'_> {
    fn drop(&mut self) {
        let _ = self.0.set_permissions(fs::Permissions::from_mode(0o400));
    }
}
fn one(fixed: &Fixed, index: usize, expected: &Expected) -> Result<(), String> {
    fixed.check(0o400)?;
    let input_path = fixed.dir.path().join(format!("input-{index}"));
    let mut writer = OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .custom_flags(O_NOFOLLOW)
        .open(&input_path)
        .map_err(io)?;
    writer.write_all(&expected.data).map_err(io)?;
    writer
        .set_permissions(fs::Permissions::from_mode(0o400))
        .map_err(io)?;
    let input_id = Identity::of(&writer.metadata().map_err(io)?);
    drop(writer);
    let mut input = OpenOptions::new()
        .read(true)
        .custom_flags(O_NOFOLLOW)
        .open(&input_path)
        .map_err(io)?;
    if Identity::of(&input.metadata().map_err(io)?) != input_id || input_id.links != 1 {
        return Err("fixed report input identity differs".into());
    }
    let denied_path = fixed.dir.path().join("stdout-read-only");
    let denied = if expected.stdout_error {
        let writer = OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o600)
            .custom_flags(O_NOFOLLOW)
            .open(&denied_path)
            .map_err(io)?;
        writer
            .set_permissions(fs::Permissions::from_mode(0o400))
            .map_err(io)?;
        let identity = Identity::of(&writer.metadata().map_err(io)?);
        drop(writer);
        let reader = OpenOptions::new()
            .read(true)
            .custom_flags(O_NOFOLLOW)
            .open(&denied_path)
            .map_err(io)?;
        if Identity::of(&reader.metadata().map_err(io)?) != identity
            || identity.links != 1
            || identity.len != 0
            || Identity::of(&fs::symlink_metadata(&denied_path).map_err(io)?) != identity
        {
            return Err("fixed report error stdout identity differs".into());
        }
        Some((reader, identity))
    } else {
        None
    };
    let guard = Refreeze(&fixed.file);
    fixed
        .file
        .set_permissions(fs::Permissions::from_mode(0o500))
        .map_err(io)?;
    fixed.check(0o500)?;
    let fd = fixed.file.as_raw_fd();
    let cwd = fixed.cwd.as_raw_fd();
    if fd < 3 || cwd < 3 || fd == cwd {
        return Err("fixed report held descriptor geometry differs".into());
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
        .stdin(Stdio::from(input.try_clone().map_err(io)?))
        .stdout(match &denied {
            Some((reader, _)) => Stdio::from(reader.try_clone().map_err(io)?),
            None => Stdio::piped(),
        })
        .stderr(Stdio::piped());
    // SAFETY: Linux x86-64 ABI, child-only async-signal-safe descriptor/limit
    // setup. Candidate held read-only and bound to original checked bytes.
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
            return Err("fixed report timeout".into());
        }
        match process.try_wait() {
            Ok(Some(s)) => {
                break s
                    .code()
                    .and_then(|n| u8::try_from(n).ok())
                    .ok_or("fixed report abnormal exit")?;
            }
            Ok(None) => std::thread::sleep(Duration::from_millis(5)),
            Err(e) => {
                let _ = process.kill();
                process.wait().map_err(io)?;
                return Err(io(e));
            }
        }
    };
    let actual = if let Some((reader, identity)) = denied {
        if process.stdout.take().is_some()
            || Identity::of(&reader.metadata().map_err(io)?) != identity
            || Identity::of(&fs::symlink_metadata(&denied_path).map_err(io)?) != identity
        {
            return Err("fixed report read-only error stdout changed".into());
        }
        let mut bytes = vec![];
        reader.take(1).read_to_end(&mut bytes).map_err(io)?;
        bytes
    } else {
        let mut bytes = vec![];
        process
            .stdout
            .take()
            .ok_or("fixed report stdout absent")?
            .take(17)
            .read_to_end(&mut bytes)
            .map_err(io)?;
        bytes
    };
    let mut byte = [0u8; 1];
    if actual != expected.stdout
        || process
            .stderr
            .take()
            .ok_or("fixed report stderr absent")?
            .read(&mut byte)
            .map_err(io)?
            != 0
    {
        return Err("fixed report exact stdout/stderr differs".into());
    }
    let consumed = input.stream_position().map_err(io)?;
    let mut data = vec![0; expected.data.len()];
    input.read_exact_at(&mut data, 0).map_err(io)?;
    if consumed != expected.consumed
        || data != expected.data
        || Identity::of(&input.metadata().map_err(io)?) != input_id
        || Identity::of(&fs::symlink_metadata(&input_path).map_err(io)?) != input_id
    {
        return Err("fixed report observed consumed bytes or retained input differs".into());
    }
    fixed.check(0o500)?;
    drop(guard);
    fixed.check(0o400)?;
    if status != expected.status {
        return Err("fixed report physical status differs from model".into());
    }
    Ok(())
}
#[test]
fn private_own_o0_line_report_fixed_preflight_no_launch() {
    let (fixed, cases) = preflight();
    assert_eq!(cases.len(), CASES.len() + 1);
    fixed.check(0o400).unwrap();
}
#[test]
#[ignore = "explicit fixed own line-report native run only after complete linked-model preflight"]
fn private_own_o0_line_report_fixed_native_opt_in() {
    let (fixed, cases) = preflight();
    for (i, expected) in cases.iter().enumerate() {
        one(&fixed, i, expected).unwrap();
    }
    fixed.check(0o400).unwrap();
}
