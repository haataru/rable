//! Private retained inode and fixed-response native runner of the original
//! read-only LineStdio profile. No public image, arguments, stdin or launch
//! handle. The enclosing source gate owns admission and the fixed corpus.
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
    path::{Path, PathBuf},
    process::{Command, Stdio},
    time::{Duration, Instant},
};
const O_NOFOLLOW: i32 = 0o400000;
const O_DIRECTORY: i32 = 0o200000;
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
pub(super) struct Fixed {
    dir: tempfile::TempDir,
    cwd: File,
    identity: Identity,
    path: PathBuf,
    file: File,
    bytes: Vec<u8>,
}
impl Fixed {
    pub(super) fn stage(bytes: Vec<u8>, parent: Option<&Path>) -> Result<Self, String> {
        let mut builder = tempfile::Builder::new();
        builder
            .prefix(".rable-own-line-exit-")
            .permissions(fs::Permissions::from_mode(0o700));
        let dir = match parent {
            Some(p) => builder.tempdir_in(p),
            None => builder.tempdir(),
        }
        .map_err(io)?;
        fs::set_permissions(dir.path(), fs::Permissions::from_mode(0o700)).map_err(io)?;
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
        writer
            .write_all(&bytes)
            .and_then(|_| writer.flush())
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
        if identity.uid != cwd.metadata().map_err(io)?.uid()
            || identity.links != 1
            || identity.mode & 0o7777 != 0o400
            || bytes.is_empty()
            || bytes.len() > 16 * 1024 * 1024
        {
            return Err("fixed line candidate not private data".into());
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
    pub(super) fn check(&self, mode: u32) -> Result<(), String> {
        let d = self.cwd.metadata().map_err(io)?;
        if !d.is_dir()
            || d.mode() & 0o7777 != 0o700
            || Identity::of(&fs::symlink_metadata(self.dir.path()).map_err(io)?) != Identity::of(&d)
        {
            return Err("fixed line private directory changed".into());
        }
        let expected = self.identity.mode(mode);
        let named = fs::symlink_metadata(&self.path).map_err(io)?;
        if !named.is_file()
            || Identity::of(&named) != expected
            || Identity::of(&self.file.metadata().map_err(io)?) != expected
            || expected.len != self.bytes.len() as u64
        {
            return Err("fixed line retained inode differs".into());
        }
        let mut actual = vec![0; self.bytes.len()];
        self.file.read_exact_at(&mut actual, 0).map_err(io)?;
        if actual != self.bytes
            || Identity::of(&self.file.metadata().map_err(io)?) != expected
            || Identity::of(&fs::symlink_metadata(&self.path).map_err(io)?) != expected
        {
            return Err("fixed line retained bytes differ".into());
        }
        Ok(())
    }

    /// Final one-way transition for the same held native-checked image.
    /// No replacement, public writable file, or alternate caller bytes.
    #[cfg(feature = "own-o0-original-line-build")]
    pub(super) fn publish(self, output: &Destination) -> Result<(), String> {
        self.check(0o400)?;
        let guard = Refreeze(&self.file);
        self.file
            .set_permissions(fs::Permissions::from_mode(0o500))
            .map_err(io)?;
        self.check(0o500)?;
        output.install(&self.file)?;

        std::mem::forget(guard);
        Ok(())
    }
}
/// Held real output parent. The final link names the validated inode
/// through its descriptor, not a replaceable staging path. A late existing
/// leaf (including symlink) always fails. Not a defense against a same-uid
/// process changing the original owner's private directories.
#[cfg(feature = "own-o0-original-line-build")]
pub(super) struct Destination {
    parent: PathBuf,
    held: File,
    leaf: std::ffi::CString,
    name: std::ffi::OsString,
}

#[cfg(feature = "own-o0-original-line-build")]
impl Destination {
    pub(super) fn new(output: &Path) -> Result<Self, String> {
        use std::os::unix::ffi::OsStrExt;
        let name = output
            .file_name()
            .ok_or("line output must name a file")?
            .to_owned();
        let parent = fs::canonicalize(
            output
                .parent()
                .filter(|p| !p.as_os_str().is_empty())
                .unwrap_or(Path::new(".")),
        )
        .map_err(io)?;
        let held = OpenOptions::new()
            .read(true)
            .custom_flags(O_NOFOLLOW | O_DIRECTORY)
            .open(&parent)
            .map_err(io)?;
        let leaf =
            std::ffi::CString::new(name.as_bytes()).map_err(|_| "invalid output basename")?;
        let dest = Self {
            parent,
            held,
            leaf,
            name,
        };
        dest.check_parent()?;
        match fs::symlink_metadata(dest.parent.join(&dest.name)) {
            Ok(_) => return Err("line output already exists".into()),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
            Err(e) => return Err(io(e)),
        }
        Ok(dest)
    }

    pub(super) fn parent(&self) -> &Path {
        &self.parent
    }

    fn check_parent(&self) -> Result<(), String> {
        let open = self.held.metadata().map_err(io)?;
        let named = fs::symlink_metadata(&self.parent).map_err(io)?;
        if !open.is_dir()
            || !named.is_dir()
            || open.dev() != named.dev()
            || open.ino() != named.ino()
            || fs::canonicalize(&self.parent).map_err(io)? != self.parent
        {
            return Err("retained line output parent changed".into());
        }
        Ok(())
    }

    fn install(&self, image: &File) -> Result<(), String> {
        use std::ffi::{CString, c_char, c_int};
        self.check_parent()?;
        let source = CString::new(format!("/proc/self/fd/{}", image.as_raw_fd()))
            .map_err(|_| "invalid line descriptor path")?;
        unsafe extern "C" {
            fn linkat(
                oldfd: c_int,
                oldpath: *const c_char,
                newfd: c_int,
                newpath: *const c_char,
                flags: c_int,
            ) -> c_int;
        }
        // SAFETY: Linux linkat uses the held image via its fd symlink and
        // a single basename relative to the held parent. Both fds and
        // NUL-terminated strings stay live; AT_SYMLINK_FOLLOW resolves only
        // the source fd symlink. linkat never replaces a destination.
        if unsafe {
            linkat(
                -100,
                source.as_ptr(),
                self.held.as_raw_fd(),
                self.leaf.as_ptr(),
                0x400,
            )
        } != 0
        {
            return Err(format!(
                "cannot publish {}: {}",
                self.parent.join(&self.name).display(),
                std::io::Error::last_os_error()
            ));
        }
        Ok(())
    }
}

#[derive(Debug)]
pub(super) struct Expected {
    pub(super) data: Vec<u8>,
    pub(super) status: u8,
    pub(super) consumed: u64,
    pub(super) read_error: bool,
}
struct Refreeze<'a>(&'a File);
impl Drop for Refreeze<'_> {
    fn drop(&mut self) {
        let _ = self.0.set_permissions(fs::Permissions::from_mode(0o400));
    }
}
pub(super) fn one(fixed: &Fixed, index: usize, expected: &Expected) -> Result<(), String> {
    fixed.check(0o400)?;
    let input_path = fixed.dir.path().join(format!("input-{index}"));
    let mut writer = OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .custom_flags(O_NOFOLLOW)
        .open(&input_path)
        .map_err(io)?;
    if expected.read_error && (!expected.data.is_empty() || expected.consumed != 0) {
        return Err("initial read failure fixture must be empty".into());
    }
    writer
        .write_all(&expected.data)
        .and_then(|_| writer.flush())
        .map_err(io)?;
    writer.rewind().map_err(io)?;
    writer
        .set_permissions(fs::Permissions::from_mode(0o400))
        .map_err(io)?;
    let input_id = Identity::of(&writer.metadata().map_err(io)?);
    // EBADF on the initially write-only file represents the original
    // initial read error, never a successful prefix followed by an error.
    let reader = OpenOptions::new()
        .read(true)
        .custom_flags(O_NOFOLLOW)
        .open(&input_path)
        .map_err(io)?;
    let mut input = if expected.read_error {
        writer
    } else {
        drop(writer);
        reader.try_clone().map_err(io)?
    };
    if Identity::of(&reader.metadata().map_err(io)?) != input_id {
        return Err("held input readback descriptor differs".into());
    }
    if Identity::of(&input.metadata().map_err(io)?) != input_id || input_id.links != 1 {
        return Err("fixed line input identity differs".into());
    }
    let guard = Refreeze(&fixed.file);
    fixed
        .file
        .set_permissions(fs::Permissions::from_mode(0o500))
        .map_err(io)?;
    fixed.check(0o500)?;
    let fd = fixed.file.as_raw_fd();
    let cwd = fixed.cwd.as_raw_fd();
    if fd < 3 || cwd < 3 || fd == cwd {
        return Err("fixed line held descriptor geometry differs".into());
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
        .stdout(Stdio::piped())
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
            return Err("fixed line timeout".into());
        }
        match process.try_wait() {
            Ok(Some(s)) => {
                break s
                    .code()
                    .and_then(|n| u8::try_from(n).ok())
                    .ok_or("fixed line abnormal exit")?;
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
        .ok_or("fixed line stdout absent")?
        .read(&mut byte)
        .map_err(io)?
        != 0
        || process
            .stderr
            .take()
            .ok_or("fixed line stderr absent")?
            .read(&mut byte)
            .map_err(io)?
            != 0
    {
        return Err("fixed line unexpected stdout/stderr".into());
    }
    let consumed = input.stream_position().map_err(io)?;
    let mut data = vec![0; expected.data.len()];
    reader.read_exact_at(&mut data, 0).map_err(io)?;
    if consumed != expected.consumed
        || data != expected.data
        || Identity::of(&input.metadata().map_err(io)?) != input_id
        || Identity::of(&fs::symlink_metadata(&input_path).map_err(io)?) != input_id
    {
        return Err("fixed line observed consumed bytes or retained input differs".into());
    }
    fixed.check(0o500)?;
    drop(guard);
    fixed.check(0o400)?;
    if status != expected.status {
        return Err("fixed line physical status differs from model".into());
    }
    Ok(())
}

#[cfg(all(test, feature = "own-o0-original-line-build"))]
mod tests {
    use super::*;
    #[test]
    fn held_line_publication_late_leaf_and_substituted_inode_never_replace() {
        let directory = tempfile::tempdir().unwrap();
        let output = directory.path().join("output");
        let target = Destination::new(&output).unwrap();
        // Internal filesystem helper exercised with inert data, no compiler
        // admission, no execution, and no generated ELF in this unit test.
        let candidate = Fixed::stage(b"inert".to_vec(), Some(target.parent())).unwrap();
        fs::write(&output, b"late").unwrap();
        assert!(candidate.publish(&target).is_err());
        assert_eq!(fs::read(&output).unwrap(), b"late");
        let other = directory.path().join("other");
        let target = Destination::new(&other).unwrap();
        let candidate = Fixed::stage(b"inert".to_vec(), Some(target.parent())).unwrap();
        fs::rename(&candidate.path, candidate.dir.path().join("old")).unwrap();
        fs::write(&candidate.path, b"inert").unwrap();
        fs::set_permissions(&candidate.path, fs::Permissions::from_mode(0o400)).unwrap();
        assert!(candidate.publish(&target).is_err());
        assert!(!other.exists());
        let target = Destination::new(&other).unwrap();
        let candidate = Fixed::stage(b"inert".to_vec(), Some(target.parent())).unwrap();
        let identity = candidate.identity;
        candidate.publish(&target).unwrap();
        let published = fs::metadata(&other).unwrap();
        assert_eq!(
            (
                published.dev(),
                published.ino(),
                published.mode() & 0o7777,
                published.nlink()
            ),
            (identity.dev, identity.ino, 0o500, 1)
        );
        assert_eq!(fs::read(other).unwrap(), b"inert");
    }
}
