// Fixed physical stdio smoke, never a normal test or arbitrary program path.
use super::{SOURCE, checked, modular_proof, proof};
use crate::o0::byte_stdio_model::{FUEL, Report};
use rable_semantics::{Stdin, Stdout, model_linux_pure_byte_stdio_elf};
use std::{
    fs::{self, File, OpenOptions},
    io::{Read, Write},
    os::{
        fd::AsRawFd,
        unix::{
            fs::{FileExt, MetadataExt, OpenOptionsExt, PermissionsExt},
            process::CommandExt,
        },
    },
    path::{Path, PathBuf},
    process::{Command, Stdio},
    time::{Duration, Instant},
};

const O_NOFOLLOW: i32 = 0o400000;
const O_DIRECTORY: i32 = 0o200000;
const CASES: [(Stdin, Stdout); 8] = [
    (Stdin::Byte(b'a'), Stdout::Success),
    (Stdin::Byte(b'z'), Stdout::Success),
    (Stdin::Byte(b'!'), Stdout::Success),
    (Stdin::Byte(0), Stdout::Success),
    (Stdin::Byte(255), Stdout::Success),
    (Stdin::Eof, Stdout::Success),
    (Stdin::Error, Stdout::Success),
    (Stdin::Byte(b'a'), Stdout::Error),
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
    image_path: PathBuf,
    file: File,
    identity: Identity,
    bytes: Vec<u8>,
}
impl Fixed {
    fn stage(bytes: Vec<u8>) -> Result<Self, String> {
        let dir = tempfile::Builder::new()
            .prefix("rable-fixed-own-byte-stdio-")
            .permissions(fs::Permissions::from_mode(0o700))
            .tempdir()
            .map_err(io)?;
        let cwd = OpenOptions::new()
            .read(true)
            .custom_flags(O_NOFOLLOW | O_DIRECTORY)
            .open(dir.path())
            .map_err(io)?;
        let image_path = dir.path().join("candidate");
        let mut writer = OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o600)
            .custom_flags(O_NOFOLLOW)
            .open(&image_path)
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
            .open(&image_path)
            .map_err(io)?;
        if identity.uid != cwd.metadata().map_err(io)?.uid()
            || identity.mode & 0o7777 != 0o400
            || identity.links != 1
            || bytes.len() > 16 * 1024 * 1024
        {
            return Err("fixed byte stdio candidate not private data".into());
        }
        let s = Self {
            dir,
            cwd,
            image_path,
            file,
            identity,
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
            return Err("fixed stdio private directory differs".into());
        }
        let expected = self.identity.mode(mode);
        let named = fs::symlink_metadata(&self.image_path).map_err(io)?;
        if !named.is_file()
            || Identity::of(&named) != expected
            || Identity::of(&self.file.metadata().map_err(io)?) != expected
            || expected.len != self.bytes.len() as u64
        {
            return Err("fixed stdio retained identity differs".into());
        }
        let mut actual = vec![0; self.bytes.len()];
        self.file.read_exact_at(&mut actual, 0).map_err(io)?;
        if actual != self.bytes
            || Identity::of(&self.file.metadata().map_err(io)?) != expected
            || Identity::of(&fs::symlink_metadata(&self.image_path).map_err(io)?) != expected
        {
            return Err("fixed stdio retained bytes differ".into());
        }
        Ok(())
    }
}
fn new_file(path: &Path, bytes: &[u8]) -> Result<(), String> {
    let mut f = OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .custom_flags(O_NOFOLLOW)
        .open(path)
        .map_err(io)?;
    f.write_all(bytes).map_err(io)
}
struct Refreeze<'a>(&'a File);
impl Drop for Refreeze<'_> {
    fn drop(&mut self) {
        let _ = self.0.set_permissions(fs::Permissions::from_mode(0o400));
    }
}
// Only fixed single-byte regular files, never caller supplied paths or args.
fn one(fixed: &Fixed, index: usize, expected: (u8, Option<u8>)) -> Result<(), String> {
    fixed.check(0o400)?;
    let (input, output) = CASES[index];
    let in_path = fixed.dir.path().join(format!("input-{index}"));
    let out_path = fixed.dir.path().join(format!("output-{index}"));
    let data = match input {
        Stdin::Byte(n) => vec![n],
        _ => vec![],
    };
    new_file(&in_path, &data)?;
    new_file(&out_path, &[])?;
    let stdin = OpenOptions::new()
        .read(input != Stdin::Error)
        .write(input == Stdin::Error)
        .custom_flags(O_NOFOLLOW)
        .open(&in_path)
        .map_err(io)?;
    let stdout = OpenOptions::new()
        .read(output == Stdout::Error)
        .write(output == Stdout::Success)
        .custom_flags(O_NOFOLLOW)
        .open(&out_path)
        .map_err(io)?;
    let guard = Refreeze(&fixed.file);
    fixed
        .file
        .set_permissions(fs::Permissions::from_mode(0o500))
        .map_err(io)?;
    fixed.check(0o500)?;
    let fd = fixed.file.as_raw_fd();
    let cwd = fixed.cwd.as_raw_fd();
    if fd < 3 || cwd < 3 || fd == cwd {
        return Err("fixed stdio held descriptor geometry".into());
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
        .stdin(stdin)
        .stdout(stdout)
        .stderr(Stdio::piped());
    // SAFETY: Linux x86-64 ABI, child-only async-signal-safe descriptor/limit
    // setup. Exact read-only candidate descriptor retained and checked above.
    unsafe {
        child.pre_exec(move || {
            for (resource, bound) in [(0, 1), (1, 1), (4, 0), (9, 64 * 1024 * 1024)] {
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
            return Err("fixed stdio timeout".into());
        }
        match process.try_wait() {
            Ok(Some(s)) => {
                break s
                    .code()
                    .and_then(|n| u8::try_from(n).ok())
                    .ok_or("fixed stdio abnormal exit")?;
            }
            Ok(None) => std::thread::sleep(Duration::from_millis(5)),
            Err(e) => {
                let _ = process.kill();
                process.wait().map_err(io)?;
                return Err(io(e));
            }
        }
    };
    let mut b = [0u8; 1];
    if process
        .stderr
        .take()
        .ok_or("fixed stdio stderr absent")?
        .read(&mut b)
        .map_err(io)?
        != 0
    {
        return Err("fixed stdio unexpected stderr".into());
    }
    let mut actual = vec![];
    let out = OpenOptions::new()
        .read(true)
        .custom_flags(O_NOFOLLOW)
        .open(&out_path)
        .map_err(io)?;
    if out.metadata().map_err(io)?.len() > 1 {
        return Err("fixed stdio output exceeds bound".into());
    }
    out.take(2).read_to_end(&mut actual).map_err(io)?;
    fixed.check(0o500)?;
    drop(guard);
    fixed.check(0o400)?;
    if status != expected.0 || actual != expected.1.into_iter().collect::<Vec<_>>() {
        return Err("fixed stdio actual status/output differs".into());
    }
    Ok(())
}
type Expected = (u8, Option<u8>);
fn preflight() -> Vec<(Fixed, Vec<Expected>)> {
    // The entire retained-image model catalog is verified before physical
    // execution is permitted for either fixture. These exact retained bytes,
    // not a re-link/rebuild, are subsequently staged to read-only descriptors.
    let images = [checked(&proof(SOURCE)), checked(&modular_proof())];
    let mut preflight = vec![];
    for (bytes, report) in images {
        assert_eq!(
            report,
            Report {
                cases: 516,
                distinct: 514,
                calls: 512
            }
        );
        let mut expected = vec![];
        for (input, output) in CASES {
            let obs = model_linux_pure_byte_stdio_elf(&bytes, FUEL, input, output).unwrap();
            expected.push((obs.stdio.elf.exit, obs.stdio.stdout_byte()));
        }
        preflight.push((Fixed::stage(bytes).unwrap(), expected));
    }
    preflight
}
#[test]
fn private_own_o0_byte_stdio_fixed_native_preflight_no_launch() {
    let preflight = preflight();
    assert_eq!(preflight.len(), 2);
    for (fixed, expected) in &preflight {
        assert_eq!(expected.len(), CASES.len());
        fixed.check(0o400).unwrap();
    }
}
#[test]
#[ignore = "explicit fixed own byte stdio native run only after complete linked-model preflight"]
fn private_own_o0_byte_stdio_fixed_native_opt_in() {
    let preflight = preflight();
    for (fixed, expected) in &preflight {
        for (index, want) in expected.iter().copied().enumerate() {
            one(fixed, index, want).unwrap();
        }
    }
    for (fixed, _) in &preflight {
        fixed.check(0o400).unwrap();
    }
}
