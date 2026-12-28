//! Explicitly ignored fixed normal FileBuffer smoke. All 1128 existing
//! threshold/abstract host rows on the same held original images precede any
//! execute permission. No arbitrary path/source, denial injection or sweep.
use super::{
    Candidate, Case, Catalog, FUEL, IMAGE_LIMIT, Identity, R, Retained, err, io,
    model_linux_file_elf,
};
use rable_semantics::{FileClosePolicy, FileOpenPolicy, FileReadPolicy, OpenFailure};
use std::{
    collections::BTreeSet,
    ffi::OsString,
    fs::{self, File, OpenOptions},
    io::{Read, Write},
    os::{
        fd::AsRawFd,
        unix::{
            ffi::OsStringExt,
            fs::{FileExt, OpenOptionsExt, PermissionsExt},
            process::CommandExt,
        },
    },
    process::{Command, Stdio},
    time::{Duration, Instant},
};
#[derive(Clone, Copy)]
struct Fixed {
    case: Case,
    count: usize,
    expected: u8,
    name: &'static [u8],
    contents: Option<&'static [u8]>,
    threshold: u64,
    open: FileOpenPolicy,
    read: Option<FileReadPolicy>,
}
const CASES: [Fixed; 5] = [
    Fixed {
        case: Case::Base,
        count: 535,
        expected: 3,
        name: b"a",
        contents: None,
        threshold: 1,
        open: FileOpenPolicy::Deny(OpenFailure::ProbeOpen),
        read: None,
    },
    Fixed {
        case: Case::Payload,
        count: 535,
        expected: 8,
        name: b"a",
        contents: Some(&[255]),
        threshold: 1,
        open: FileOpenPolicy::Opened,
        read: Some(FileReadPolicy::Data(255)),
    },
    Fixed {
        case: Case::Large,
        count: 29,
        expected: 0,
        name: b"a",
        contents: Some(&[42]),
        threshold: 1_048_576,
        open: FileOpenPolicy::Opened,
        read: Some(FileReadPolicy::Data(42)),
    },
    Fixed {
        case: Case::StrictNonUtf8,
        count: 2,
        expected: 6,
        name: &[255],
        contents: Some(&[42]),
        threshold: 1,
        open: FileOpenPolicy::Opened,
        read: None,
    },
    Fixed {
        case: Case::RawNonUtf8,
        count: 27,
        expected: 0,
        name: &[255],
        contents: Some(&[42]),
        threshold: 1,
        open: FileOpenPolicy::Opened,
        read: Some(FileReadPolicy::Data(42)),
    },
];
impl Retained {
    fn check_mode(&self, mode: u32) -> R<()> {
        if !matches!(mode, 0o400 | 0o500) || self.id.mode & 0o7777 != 0o400 {
            return Err(err("fixed smoke invalid mode"));
        }
        let expected = Identity {
            mode: (self.id.mode & !0o7777) | mode,
            ..self.id
        };
        let dir = self.held_dir.metadata().map_err(io)?;
        let named_dir = fs::symlink_metadata(self.dir.path()).map_err(io)?;
        let named = fs::symlink_metadata(&self.path).map_err(io)?;
        if !dir.is_dir()
            || !named_dir.is_dir()
            || Identity::of(&dir) != self.dir_id
            || Identity::of(&named_dir) != self.dir_id
            || self.dir_id.mode & 0o7777 != 0o700
            || !named.is_file()
            || Identity::of(&named) != expected
            || expected.links != 1
            || expected.uid != self.dir_id.uid
            || expected.len != self.bytes.len() as u64
            || !(1..=IMAGE_LIMIT).contains(&expected.len)
        {
            return Err(err("fixed retained mode or inode differs"));
        }
        let verify = |file: &File| -> R<()> {
            if Identity::of(&file.metadata().map_err(io)?) != expected {
                return Err(err("fixed held original identity differs"));
            }
            let mut b = vec![0; self.bytes.len()];
            file.read_exact_at(&mut b, 0).map_err(io)?;
            if b != self.bytes || Identity::of(&file.metadata().map_err(io)?) != expected {
                return Err(err("fixed held original bytes differ"));
            }
            Ok(())
        };
        verify(&self.file)?;
        let reopened = OpenOptions::new()
            .read(true)
            .custom_flags(0o400000)
            .open(&self.path)
            .map_err(io)?;
        verify(&reopened)?;
        let inventory = fs::read_dir(self.dir.path())
            .map_err(io)?
            .map(|e| e.map(|e| e.file_name()))
            .collect::<Result<BTreeSet<_>, _>>()
            .map_err(io)?;
        if inventory != [std::ffi::OsString::from("original")].into()
            || Identity::of(&fs::symlink_metadata(&self.path).map_err(io)?) != expected
        {
            return Err(err("fixed original inventory/name changed"));
        }
        Ok(())
    }
}
/// Separate held 0700 working directory. The sole original fixture file is
/// immutable 0400 and kept open; missing fixture is an exactly empty dir.
/// Name and contents are only from the fixed source catalog, never external.
struct Fixture {
    case: usize,
    dir: tempfile::TempDir,
    held_dir: File,
    dir_id: Identity,
    file: Option<(File, Identity)>,
}
impl Fixture {
    fn stage(case: usize) -> R<Self> {
        let c = *CASES
            .get(case)
            .ok_or_else(|| err("outside fixed file fixture catalog"))?;
        let dir = tempfile::Builder::new()
            .prefix("rable-own-file-fixture-")
            .permissions(fs::Permissions::from_mode(0o700))
            .tempdir()
            .map_err(io)?;
        let held_dir = OpenOptions::new()
            .read(true)
            .custom_flags(0o200000 | 0o400000)
            .open(dir.path())
            .map_err(io)?;
        let initial = Identity::of(&held_dir.metadata().map_err(io)?);
        if initial.mode & 0o7777 != 0o700
            || initial != Identity::of(&fs::symlink_metadata(dir.path()).map_err(io)?)
        {
            return Err(err("fixed work directory identity differs"));
        }
        let path = dir.path().join(OsString::from_vec(c.name.to_vec()));
        let file = if let Some(contents) = c.contents {
            let mut writer = OpenOptions::new()
                .write(true)
                .create_new(true)
                .mode(0o600)
                .custom_flags(0o400000)
                .open(&path)
                .map_err(io)?;
            writer.write_all(contents).map_err(io)?;
            writer
                .set_permissions(fs::Permissions::from_mode(0o400))
                .map_err(io)?;
            let id = Identity::of(&writer.metadata().map_err(io)?);
            let reader = OpenOptions::new()
                .read(true)
                .custom_flags(0o400000)
                .open(&path)
                .map_err(io)?;
            if Identity::of(&reader.metadata().map_err(io)?) != id {
                return Err(err("fixed fixture writer/reader identity differs"));
            }
            drop(writer);
            Some((reader, id))
        } else {
            None
        };
        let dir_id = Identity::of(&held_dir.metadata().map_err(io)?);
        if (dir_id.dev, dir_id.ino, dir_id.uid, dir_id.mode)
            != (initial.dev, initial.ino, initial.uid, initial.mode)
        {
            return Err(err("fixed fixture dir replaced"));
        }
        let result = Self {
            case,
            dir,
            held_dir,
            dir_id,
            file,
        };
        result.check()?;
        Ok(result)
    }
    fn check(&self) -> R<()> {
        let c = CASES[self.case];
        let dir = self.held_dir.metadata().map_err(io)?;
        let named = fs::symlink_metadata(self.dir.path()).map_err(io)?;
        if !dir.is_dir()
            || !named.is_dir()
            || Identity::of(&dir) != self.dir_id
            || Identity::of(&named) != self.dir_id
            || self.dir_id.mode & 0o7777 != 0o700
        {
            return Err(err("fixed fixture directory differs"));
        }
        let names = fs::read_dir(self.dir.path())
            .map_err(io)?
            .map(|e| e.map(|e| e.file_name()))
            .collect::<Result<BTreeSet<_>, _>>()
            .map_err(io)?;
        let name = OsString::from_vec(c.name.to_vec());
        let path = self.dir.path().join(&name);
        match (&self.file, c.contents) {
            (None, None) => {
                if !names.is_empty()
                    || !matches!(fs::symlink_metadata(&path),Err(e) if e.kind()==std::io::ErrorKind::NotFound)
                {
                    return Err(err("fixed missing file appeared"));
                }
            }
            (Some((file, id)), Some(want)) => {
                if names != [name].into()
                    || id.mode & 0o7777 != 0o400
                    || id.links != 1
                    || id.uid != self.dir_id.uid
                    || id.len != want.len() as u64
                {
                    return Err(err("fixed fixture inventory or extent differs"));
                }
                let m = fs::symlink_metadata(&path).map_err(io)?;
                if !m.is_file() || Identity::of(&m) != *id {
                    return Err(err("fixed fixture pathname identity differs"));
                }
                let check = |file: &File| -> R<()> {
                    let mut actual = vec![0; want.len()];
                    if Identity::of(&file.metadata().map_err(io)?) != *id {
                        return Err(err("fixed fixture held file identity differs"));
                    }
                    file.read_exact_at(&mut actual, 0).map_err(io)?;
                    if actual != want || Identity::of(&file.metadata().map_err(io)?) != *id {
                        return Err(err("fixed fixture original bytes differ"));
                    }
                    Ok(())
                };
                check(file)?;
                check(
                    &OpenOptions::new()
                        .read(true)
                        .custom_flags(0o400000)
                        .open(&path)
                        .map_err(io)?,
                )?;
            }
            _ => return Err(err("fixed fixture file/catalog mismatch")),
        }
        Ok(())
    }
}
struct Original {
    case: usize,
    image: Retained,
    fixture: Fixture,
}
impl Original {
    fn stage(case: usize) -> R<Self> {
        let fixed = *CASES
            .get(case)
            .ok_or_else(|| err("outside fixed smoke catalog"))?;
        let proof = fixed.case.proof()?;
        let c = Candidate::build(&proof)?;
        let config = c.config();
        let runtime = crate::buffer_link::compile_buffer_runtime_config(
            config.utf8,
            config.bulk,
            true,
            config.path_valid,
        )?;
        let image = Retained::link(&c, &runtime)?;
        let original = Self {
            case,
            image,
            fixture: Fixture::stage(case)?,
        };
        original.verify()?;
        Ok(original)
    }
    fn verify(&self) -> R<u8> {
        let fixed = CASES[self.case];
        self.image.check_mode(0o400)?;
        self.fixture.check()?;
        let proof = fixed.case.proof()?;
        let c = Candidate::build(&proof)?;
        c.bind_linked_image(&self.image.bytes)?;
        let catalog = Catalog::prepare(fixed.case, &proof)?;
        let rows = catalog.rows(&proof)?;
        if rows.len() != fixed.count {
            return Err(err("fixed File smoke row count differs"));
        }
        let mut selected = 0;
        for row in rows {
            self.image.check_mode(0o400)?;
            let actual = model_linux_file_elf(&self.image.bytes, FUEL, row.policy)?;
            row.compare(&actual)?;
            if row.policy.path == fixed.name
                && row.policy.allow_mmap_at_most == fixed.threshold
                && row.policy.open == fixed.open
                && row.policy.read == fixed.read
                && row.policy.close == FileClosePolicy::Closed
            {
                if actual.elf.exit != fixed.expected {
                    return Err(err("fixed selected original File result differs"));
                }
                selected += 1;
            }
            self.image.check_mode(0o400)?;
        }
        if selected != 1 {
            return Err(err("fixed selected File row absent or duplicated"));
        }
        self.fixture.check()?;
        c.bind_linked_image(&self.image.bytes)?;
        Ok(fixed.expected)
    }
}
struct Batch(Vec<Original>);
impl Batch {
    fn stage() -> R<Self> {
        let b = Self(
            (0..CASES.len())
                .map(Original::stage)
                .collect::<R<Vec<_>>>()?,
        );
        b.check()?;
        Ok(b)
    }
    fn check(&self) -> R<()> {
        if self.0.len() != CASES.len() {
            return Err(err("fixed original File catalog extent"));
        }
        let mut ids = BTreeSet::new();
        for (i, o) in self.0.iter().enumerate() {
            if o.case != i || o.fixture.case != i {
                return Err(err("fixed source/work fixture order differs"));
            }
            for id in [
                Some(o.image.id),
                Some(o.image.dir_id),
                Some(o.fixture.dir_id),
                o.fixture.file.as_ref().map(|(_, i)| *i),
            ]
            .into_iter()
            .flatten()
            {
                if !ids.insert((id.dev, id.ino)) {
                    return Err(err("fixed original/fixture inode alias"));
                }
            }
            o.image.check_mode(0o400)?;
            o.fixture.check()?;
        }
        Ok(())
    }
}
fn child(o: &Original) -> R<u8> {
    o.fixture.check()?;
    o.image.check_mode(0o500)?;
    let fd = o.image.file.as_raw_fd();
    let cwd = o.fixture.held_dir.as_raw_fd();
    if fd < 3 || cwd < 3 || fd == cwd {
        return Err(err("fixed held descriptor geometry differs"));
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
    // SAFETY: Linux x86-64 child only, async-signal-safe fixed descriptor
    // and limit calls. All identities and selected model rows checked above.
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
    let mut process = command.spawn().map_err(io)?;
    let deadline = Instant::now() + Duration::from_secs(5);
    let status = loop {
        if Instant::now() >= deadline {
            let _ = process.kill();
            process.wait().map_err(io)?;
            return Err(err("fixed child deadline exceeded"));
        }
        match process.try_wait() {
            Ok(Some(s)) => {
                break s
                    .code()
                    .and_then(|n| u8::try_from(n).ok())
                    .ok_or_else(|| err("fixed abnormal child"))?;
            }
            Ok(None) => std::thread::sleep(Duration::from_millis(5)),
            Err(e) => {
                let _ = process.kill();
                process.wait().map_err(io)?;
                return Err(io(e));
            }
        }
    };
    let mut out = [0u8; 1];
    let mut stderr = [0u8; 1];
    if process
        .stdout
        .take()
        .ok_or_else(|| err("fixed stdout missing"))?
        .read(&mut out)
        .map_err(io)?
        != 0
        || process
            .stderr
            .take()
            .ok_or_else(|| err("fixed stderr absent"))?
            .read(&mut stderr)
            .map_err(io)?
            != 0
    {
        return Err(err("fixed actual stdout or stderr differs"));
    }
    o.image.check_mode(0o500)?;
    o.fixture.check()?;
    Ok(status)
}
fn run_once(batch: &Batch, o: &Original) -> R<u8> {
    batch.check()?;
    let expected = o.verify()?;
    struct Refreeze<'a>(&'a File);
    impl Drop for Refreeze<'_> {
        fn drop(&mut self) {
            let _ = self.0.set_permissions(fs::Permissions::from_mode(0o400));
        }
    }
    let guard = Refreeze(&o.image.file);
    o.image
        .file
        .set_permissions(fs::Permissions::from_mode(0o500))
        .map_err(io)?;
    let actual = child(o).and_then(|v| {
        if v == expected {
            Ok(v)
        } else {
            Err(err("fixed original normal File result differs"))
        }
    });
    o.image
        .file
        .set_permissions(fs::Permissions::from_mode(0o400))
        .map_err(io)?;
    drop(guard);
    batch.check()?;
    actual
}
#[test]
fn fixed_original_file_threshold_preflight_all_rows_no_launch() {
    let batch = Batch::stage().unwrap();
    batch.check().unwrap();
    let missing = &batch.0[0].fixture;
    let unexpected = missing.dir.path().join("a");
    fs::write(&unexpected, [42]).unwrap();
    assert!(batch.check().is_err());
    fs::remove_file(&unexpected).unwrap();
    batch.check().unwrap();
    let fixture = &batch.0[1].fixture;
    let path = fixture.dir.path().join("a");
    fs::set_permissions(&path, fs::Permissions::from_mode(0o600)).unwrap();
    fs::write(&path, [42]).unwrap();
    fs::set_permissions(&path, fs::Permissions::from_mode(0o400)).unwrap();
    assert!(batch.check().is_err());
    fs::set_permissions(&path, fs::Permissions::from_mode(0o600)).unwrap();
    fs::write(&path, [255]).unwrap();
    fs::set_permissions(&path, fs::Permissions::from_mode(0o400)).unwrap();
    batch.check().unwrap();
    let backup = fixture.dir.path().join("held-original");
    fs::rename(&path, &backup).unwrap();
    let mut replacement = OpenOptions::new()
        .create_new(true)
        .write(true)
        .mode(0o600)
        .custom_flags(0o400000)
        .open(&path)
        .unwrap();
    replacement.write_all(&[255]).unwrap();
    replacement
        .set_permissions(fs::Permissions::from_mode(0o400))
        .unwrap();
    drop(replacement);
    assert!(batch.check().is_err());
    fs::remove_file(&path).unwrap();
    fs::rename(&backup, &path).unwrap();
    batch.check().unwrap();
    assert!(batch.0[0].image.check_mode(0o500).is_err());
}
#[test]
#[ignore = "requires separate explicit approval for five fixed original FileBuffer normal/missing/UTF8 processes"]
fn fixed_original_own_o0_five_file_threshold_cases_only() {
    assert_eq!(
        std::env::var("RABLE_FIXED_OWN_O0_FILE_THRESHOLD_ACCEPTANCE").as_deref(),
        Ok("approved-fixed-five-file-threshold"),
        "fixed File smoke requires separate explicit opt-in"
    );
    let batch = Batch::stage().expect("all1128 original File threshold rows before any process");
    let statuses = batch
        .0
        .iter()
        .map(|o| run_once(&batch, o).expect("fixed original File normal process"))
        .collect::<Vec<_>>();
    assert_eq!(statuses, [3, 8, 0, 6, 0]);
    batch.check().unwrap();
    eprintln!(
        "fixed own implicit File normal/missing/UTF8 Linux statuses: {statuses:?}; input contents/inodes unchanged"
    );
}
