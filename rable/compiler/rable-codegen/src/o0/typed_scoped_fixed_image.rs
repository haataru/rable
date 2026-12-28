//! Three exact normal Linux scoped loan observations, opt-in and ignored.
//! All 25 source, reference, and actual machine histories precede any child.
//! No source/path inputs, denial sweep, retries, or public/CLI execution.
use super::{Case, Ready, ResultOf, err, pair_fixture, single_fixture};
use std::{
    collections::BTreeSet,
    fs::{self, File, Metadata, OpenOptions},
    io::{Read, Write},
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
const NOFOLLOW: i32 = 0o400000;
const DIRECTORY: i32 = 0o200000;
const FILE_LIMIT: u64 = 16 * 1024 * 1024;
const DEADLINE: Duration = Duration::from_secs(5);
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
    fn of(m: &Metadata) -> Self {
        Self {
            dev: m.dev(),
            ino: m.ino(),
            uid: m.uid(),
            mode: m.mode(),
            len: m.len(),
            links: m.nlink(),
        }
    }
    fn with_mode(self, mode: u32) -> Self {
        Self {
            mode: (self.mode & !0o7777) | mode,
            ..self
        }
    }
}
/// Exact original retained file. No conversion into Ready without all
/// source/model histories in the parent and no path getter.
pub(super) struct Image {
    dir: tempfile::TempDir,
    directory: File,
    dir_identity: Identity,
    path: PathBuf,
    file: File,
    identity: Identity,
    pub(super) bytes: Vec<u8>,
}
impl Image {
    pub(super) fn link(object: &[u8], runtime: &[u8]) -> ResultOf<Self> {
        let dir = tempfile::Builder::new()
            .prefix("rable-fixed-own-scoped-")
            .permissions(fs::Permissions::from_mode(0o700))
            .tempdir()
            .map_err(io)?;
        let directory = OpenOptions::new()
            .read(true)
            .custom_flags(NOFOLLOW | DIRECTORY)
            .open(dir.path())
            .map_err(io)?;
        let initial = directory.metadata().map_err(io)?;
        if !initial.is_dir()
            || initial.mode() & 0o7777 != 0o700
            || Identity::of(&initial)
                != Identity::of(&fs::symlink_metadata(dir.path()).map_err(io)?)
        {
            return Err(err("private fixed directory identity differs"));
        }
        let path = dir.path().join("original");
        if fs::symlink_metadata(&path)
            .err()
            .is_none_or(|e| e.kind() != std::io::ErrorKind::NotFound)
        {
            return Err(err("fixed original already exists or inaccessible"));
        }
        crate::link_parts(object, Some(runtime), None, &path)?;
        let file = OpenOptions::new()
            .read(true)
            .custom_flags(NOFOLLOW)
            .open(&path)
            .map_err(io)?;
        let meta = file.metadata().map_err(io)?;
        if !meta.is_file()
            || meta.nlink() != 1
            || meta.uid() != initial.uid()
            || !(1..=FILE_LIMIT).contains(&meta.len())
        {
            return Err(err("fixed original inode differs"));
        }
        file.set_permissions(fs::Permissions::from_mode(0o400))
            .map_err(io)?;
        let identity = Identity::of(&file.metadata().map_err(io)?);
        let dir_identity = Identity::of(&directory.metadata().map_err(io)?);
        if dir_identity.dev != initial.dev()
            || dir_identity.ino != initial.ino()
            || dir_identity.uid != initial.uid()
            || dir_identity.mode != initial.mode()
        {
            return Err(err("fixed directory changed during link"));
        }
        let mut bytes = vec![0; identity.len as usize];
        file.read_exact_at(&mut bytes, 0).map_err(io)?;
        let this = Self {
            dir,
            directory,
            dir_identity,
            path,
            file,
            identity,
            bytes,
        };
        this.check()?;
        Ok(this)
    }
    fn check_dir(&self) -> ResultOf<()> {
        let held = self.directory.metadata().map_err(io)?;
        let named = fs::symlink_metadata(self.dir.path()).map_err(io)?;
        if !held.is_dir()
            || !named.is_dir()
            || self.dir_identity.mode & 0o7777 != 0o700
            || Identity::of(&held) != self.dir_identity
            || Identity::of(&named) != self.dir_identity
            || self.path.parent() != Some(self.dir.path())
        {
            return Err(err("fixed original private directory changed"));
        }
        let entries = fs::read_dir(self.dir.path())
            .map_err(io)?
            .map(|e| e.map(|e| e.file_name()))
            .collect::<Result<BTreeSet<_>, _>>()
            .map_err(io)?;
        if entries != [std::ffi::OsString::from("original")].into() {
            return Err(err("fixed original private directory inventory differs"));
        }
        Ok(())
    }
    fn exact_bytes(&self, file: &File, id: Identity) -> ResultOf<()> {
        let m = file.metadata().map_err(io)?;
        if !m.is_file()
            || id.len != self.bytes.len() as u64
            || !(1..=FILE_LIMIT).contains(&id.len)
            || Identity::of(&m) != id
        {
            return Err(err("fixed original held inode identity differs"));
        }
        let mut actual = vec![0; self.bytes.len()];
        file.read_exact_at(&mut actual, 0).map_err(io)?;
        if actual != self.bytes || Identity::of(&file.metadata().map_err(io)?) != id {
            return Err(err("fixed original bytes changed"));
        }
        Ok(())
    }
    fn check_mode(&self, mode: u32) -> ResultOf<()> {
        if !matches!(mode, 0o400 | 0o500)
            || self.identity.mode & 0o7777 != 0o400
            || self.identity.links != 1
            || self.identity.uid != self.dir_identity.uid
        {
            return Err(err("fixed original mode/ownership differs"));
        }
        self.check_dir()?;
        let id = self.identity.with_mode(mode);
        let named = fs::symlink_metadata(&self.path).map_err(io)?;
        if !named.is_file() || Identity::of(&named) != id {
            return Err(err("fixed directory entry no longer names original"));
        }
        self.exact_bytes(&self.file, id)?;
        let reopened = OpenOptions::new()
            .read(true)
            .custom_flags(NOFOLLOW)
            .open(&self.path)
            .map_err(io)?;
        self.exact_bytes(&reopened, id)?;
        if Identity::of(&fs::symlink_metadata(&self.path).map_err(io)?) != id {
            return Err(err("fixed original changed during check"));
        }
        self.check_dir()
    }
    pub(super) fn check(&self) -> ResultOf<()> {
        self.check_mode(0o400)
    }
}
struct Batch([Ready; 3]);
impl Batch {
    fn stage() -> Self {
        let this = Self([
            single_fixture(Case::Simple),
            single_fixture(Case::Nested),
            pair_fixture(),
        ]);
        this.check()
            .expect("all original proof/model histories and identities before child");
        this
    }
    fn check(&self) -> ResultOf<()> {
        let mut inode = BTreeSet::new();
        let mut directories = BTreeSet::new();
        let mut histories = 0;
        for (case, ready) in [Case::Simple, Case::Nested, Case::Pair]
            .into_iter()
            .zip(&self.0)
        {
            if ready.case != case
                || ready.histories != case.histories()
                || !inode.insert((ready.image.identity.dev, ready.image.identity.ino))
                || !directories.insert((ready.image.dir_identity.dev, ready.image.dir_identity.ino))
            {
                return Err(err(
                    "fixed original batch order, histories, or identity differs",
                ));
            }
            ready.image.check()?;
            histories += ready.histories;
        }
        if histories != 25 {
            return Err(err("fixed model history coverage incomplete"));
        }
        Ok(())
    }
    fn run(self) -> ResultOf<[u8; 3]> {
        self.check()?;
        let mut observed = [0; 3];
        for (i, ready) in self.0.iter().enumerate() {
            self.check()?;
            observed[i] = run_once(ready)?;
            self.check()?;
        }
        if observed != [173, 42, 42] {
            return Err(err("fixed normal status catalog differs"));
        }
        Ok(observed)
    }
}
/// The sole child route, fixed original Ready after all 25 model histories.
/// Held executable inode and directory, no caller-selected path or arguments.
fn retained_child(ready: &Ready) -> ResultOf<u8> {
    let image = &ready.image;
    image.check_mode(0o500)?;
    let fd = image.file.as_raw_fd();
    let cwd = image.directory.as_raw_fd();
    if fd < 3 || cwd < 3 || fd == cwd {
        return Err(err("fixed descriptor geometry differs"));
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
    let mut command = Command::new(format!("/proc/self/fd/{fd}"));
    command
        .env_clear()
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    // SAFETY: Linux x86-64 child-only async-signal-safe syscalls; exact fixed
    // original held inode and directory already validated. CPU, core, file
    // and address-space limits bound the normal test; not a general sandbox.
    unsafe {
        command.pre_exec(move || {
            for (resource, bound) in [(0, 1), (1, 0), (4, 0), (9, 64 * 1024 * 1024)] {
                if setrlimit(
                    resource,
                    &Limit {
                        current: bound,
                        maximum: bound,
                    },
                ) != 0
                {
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
    let deadline = Instant::now() + DEADLINE;
    let mut child = command.spawn().map_err(io)?;
    let status = loop {
        if Instant::now() >= deadline {
            let _ = child.kill();
            child.wait().map_err(io)?;
            return Err(err("fixed child deadline exceeded"));
        }
        match child.try_wait() {
            Ok(Some(s)) => {
                break s
                    .code()
                    .and_then(|n| u8::try_from(n).ok())
                    .ok_or_else(|| err("fixed child abnormal exit"))?;
            }
            Ok(None) => std::thread::sleep(Duration::from_millis(5)),
            Err(e) => {
                let _ = child.kill();
                child.wait().map_err(io)?;
                return Err(io(e));
            }
        }
    };
    let mut byte = [0; 1];
    if child
        .stdout
        .take()
        .ok_or_else(|| err("missing fixed stdout"))?
        .read(&mut byte)
        .map_err(io)?
        != 0
        || child
            .stderr
            .take()
            .ok_or_else(|| err("missing fixed stderr"))?
            .read(&mut byte)
            .map_err(io)?
            != 0
    {
        return Err(err("unexpected fixed child stdout/stderr"));
    }
    image.check_mode(0o500)?;
    Ok(status)
}
fn run_once(ready: &Ready) -> ResultOf<u8> {
    let image = &ready.image;
    image.check()?;
    if ready.histories != ready.case.histories() {
        return Err(err("fixed preflight incomplete"));
    }
    struct Refreeze<'a>(&'a File);
    impl Drop for Refreeze<'_> {
        fn drop(&mut self) {
            let _ = self.0.set_permissions(fs::Permissions::from_mode(0o400));
        }
    }
    let refreeze = Refreeze(&image.file);
    image
        .file
        .set_permissions(fs::Permissions::from_mode(0o500))
        .map_err(io)?;
    let result = retained_child(ready);
    image
        .file
        .set_permissions(fs::Permissions::from_mode(0o400))
        .map_err(io)?;
    drop(refreeze);
    image.check()?;
    let status = result?;
    if status != ready.case.normal() {
        return Err(err("actual normal result differs from preflight"));
    }
    Ok(status)
}
#[test]
fn fixed_scoped_original_all25_preflight_and_identity_negatives_no_launch() {
    let batch = Batch::stage();
    batch.check().unwrap();
    let image = &batch.0[0].image;
    assert!(image.check_mode(0o500).is_err());
    let mut changed = image.bytes.clone();
    changed[0] ^= 1;
    fs::set_permissions(&image.path, fs::Permissions::from_mode(0o600)).unwrap();
    fs::write(&image.path, &changed).unwrap();
    fs::set_permissions(&image.path, fs::Permissions::from_mode(0o400)).unwrap();
    assert!(image.check().is_err());
    fs::set_permissions(&image.path, fs::Permissions::from_mode(0o600)).unwrap();
    fs::write(&image.path, &image.bytes).unwrap();
    fs::set_permissions(&image.path, fs::Permissions::from_mode(0o400)).unwrap();
    batch.check().unwrap();
    let backup = image.dir.path().join("held-original");
    fs::rename(&image.path, &backup).unwrap();
    let mut replacement = OpenOptions::new()
        .create_new(true)
        .write(true)
        .mode(0o600)
        .custom_flags(NOFOLLOW)
        .open(&image.path)
        .unwrap();
    replacement.write_all(&image.bytes).unwrap();
    replacement
        .set_permissions(fs::Permissions::from_mode(0o400))
        .unwrap();
    drop(replacement);
    assert!(image.check().is_err());
    fs::remove_file(&image.path).unwrap();
    fs::rename(&backup, &image.path).unwrap();
    // Directory size can change after mutations; identity-negative tests
    // need not restore authority. Hard link/symlink both fail closed.
    fs::hard_link(&image.path, image.dir.path().join("alias")).unwrap();
    assert!(image.check().is_err());
    assert!(batch.check().is_err());
    let other = &batch.0[1].image;
    let held = other.dir.path().join("held-original");
    fs::rename(&other.path, &held).unwrap();
    std::os::unix::fs::symlink(&held, &other.path).unwrap();
    assert!(other.check().is_err());
}
#[test]
#[ignore = "requires explicit approval for exactly three fixed own O0 scoped normal Linux processes"]
fn fixed_own_o0_scoped_three_original_cases_only() {
    assert_eq!(
        std::env::var("RABLE_FIXED_OWN_O0_SCOPED_ACCEPTANCE").as_deref(),
        Ok("approved-fixed-three-scoped-loan"),
        "fixed native test requires explicit opt-in"
    );
    let batch = Batch::stage();
    let observed = batch
        .run()
        .expect("fixed scoped original normal Linux outcomes");
    assert_eq!(observed, [173, 42, 42]);
    eprintln!(
        "three fixed own O0 scoped normal Linux exits {observed:?}; empty stdout/stderr; all original images restored 0400 after full 25 model histories"
    );
}
