//! The sole opt-in normal Linux smoke for seven original implicit owner
//! fixtures. Every original threshold/stdio row precedes any permission
//! transition. This is not a full independent allocation-history observer.
use super::{
    Candidate, Case, Catalog, FUEL, IMAGE_LIMIT, Identity, Policy, R, Retained, err, io,
    model_linux_byte_buffer_elf, model_linux_stdio_elf,
};
use rable_semantics::{Stdin, Stdout};
use std::{
    collections::BTreeSet,
    fs::{self, File, OpenOptions},
    io::{Read, Write},
    os::{
        fd::AsRawFd,
        unix::{
            fs::{FileExt, MetadataExt, OpenOptionsExt, PermissionsExt},
            process::CommandExt,
        },
    },
    process::{Command, Stdio},
    time::{Duration, Instant},
};
const CASES: [(Case, u8, usize); 7] = [
    (Case::Closed, 42, 5),
    (Case::FourOwners, 11, 5),
    (Case::Append, 66, 5),
    (Case::RoundTrip, 65, 5),
    (Case::EmptyUtf8, 1, 5),
    (Case::OwningResult, 1, 5),
    (Case::IoWithEmptyOwner, 0, 516),
];
const IO_BYTE: u8 = 42;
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
struct Original {
    case: usize,
    image: Retained,
}
impl Original {
    fn stage(case: usize) -> R<Self> {
        let (kind, _, _) = *CASES
            .get(case)
            .ok_or_else(|| err("outside fixed smoke catalog"))?;
        let proof = kind.proof()?;
        let c = Candidate::build(&proof)?;
        let needs = c.needs();
        let buffer = needs
            .buffer
            .then(|| crate::buffer_link::compile_buffer_runtime(needs.utf8, needs.bulk))
            .transpose()?;
        let io = needs.io.then(crate::io_link::compile_runtime).transpose()?;
        let image = Retained::link(&c, buffer.as_deref(), io.as_deref())?;
        let original = Self { case, image };
        original.verify()?;
        Ok(original)
    }
    fn verify(&self) -> R<u8> {
        let (kind, expected, count) = CASES[self.case];
        self.image.check_mode(0o400)?;
        let proof = kind.proof()?;
        let c = Candidate::build(&proof)?;
        c.bind_linked_image(&self.image.bytes)?;
        let catalog = Catalog::prepare(kind, &proof)?;
        let rows = catalog.rows(&proof)?;
        if rows.len() != count {
            return Err(err("fixed smoke exact row count differs"));
        }
        let mut normal = 0;
        for row in rows {
            self.image.check_mode(0o400)?;
            match row.policy {
                Policy::AllocatorThreshold(threshold) => {
                    let actual = model_linux_byte_buffer_elf(&self.image.bytes, FUEL, threshold)?;
                    row.compare_allocator(&actual)?;
                    if threshold == 1024 * 1024 {
                        if kind == Case::IoWithEmptyOwner || actual.exit != expected {
                            return Err(err("fixed normal allocator result differs"));
                        }
                        normal += 1;
                    }
                }
                Policy::Stdio(policy) => {
                    let actual = model_linux_stdio_elf(&self.image.bytes, FUEL, policy)?;
                    row.compare_stdio(&actual)?;
                    if policy.stdin == Stdin::Byte(IO_BYTE) && policy.stdout == Stdout::Success {
                        if kind != Case::IoWithEmptyOwner
                            || actual.elf.exit != expected
                            || actual.stdout_byte() != Some(IO_BYTE)
                        {
                            return Err(err("fixed normal stdio result differs"));
                        }
                        normal += 1;
                    }
                }
            }
            self.image.check_mode(0o400)?;
        }
        if normal != 1 {
            return Err(err("fixed smoke normal model row absent"));
        }
        c.bind_linked_image(&self.image.bytes)?;
        Ok(expected)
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
            return Err(err("fixed original catalog extent differs"));
        }
        let mut ids = BTreeSet::new();
        let mut dirs = BTreeSet::new();
        for (i, o) in self.0.iter().enumerate() {
            if o.case != i
                || !ids.insert((o.image.id.dev, o.image.id.ino))
                || !dirs.insert((o.image.dir_id.dev, o.image.dir_id.ino))
            {
                return Err(err("fixed source order or alias differs"));
            }
            o.image.check_mode(0o400)?;
        }
        Ok(())
    }
}
fn child(o: &Original) -> R<u8> {
    let x = &o.image;
    x.check_mode(0o500)?;
    let fd = x.file.as_raw_fd();
    let cwd = x.held_dir.as_raw_fd();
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
    let with_io = CASES[o.case].0 == Case::IoWithEmptyOwner;
    let mut command = Command::new(format!("/proc/self/fd/{fd}"));
    command
        .env_clear()
        .stdin(if with_io {
            Stdio::piped()
        } else {
            Stdio::null()
        })
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    // SAFETY: Linux x86-64 child only, async-signal-safe descriptor/limit
    // calls. All identities and exact normal model results checked above.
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
    if with_io {
        let result = process
            .stdin
            .take()
            .ok_or_else(|| err("fixed input absent"))
            .and_then(|mut input| input.write_all(&[IO_BYTE]).map_err(io));
        if let Err(why) = result {
            let _ = process.kill();
            let _ = process.wait();
            return Err(why);
        }
    }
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
    let mut out = vec![];
    process
        .stdout
        .take()
        .ok_or_else(|| err("fixed stdout missing"))?
        .take(2)
        .read_to_end(&mut out)
        .map_err(io)?;
    let mut stderr = [0u8; 1];
    if process
        .stderr
        .take()
        .ok_or_else(|| err("fixed stderr absent"))?
        .read(&mut stderr)
        .map_err(io)?
        != 0
        || out != if with_io { vec![IO_BYTE] } else { vec![] }
    {
        return Err(err("fixed actual stdout or stderr differs"));
    }
    x.check_mode(0o500)?;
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
            Err(err("fixed original normal Linux status differs"))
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
fn fixed_original_implicit_threshold_complete_preflight_no_launch() {
    let batch = Batch::stage().unwrap();
    batch.check().unwrap();
    let first = &batch.0[0].image;
    assert!(first.check_mode(0o500).is_err());
    let mut different = first.bytes.clone();
    different[0] ^= 1;
    fs::set_permissions(&first.path, fs::Permissions::from_mode(0o600)).unwrap();
    fs::write(&first.path, &different).unwrap();
    fs::set_permissions(&first.path, fs::Permissions::from_mode(0o400)).unwrap();
    assert!(first.check_mode(0o400).is_err());
    fs::set_permissions(&first.path, fs::Permissions::from_mode(0o600)).unwrap();
    fs::write(&first.path, &first.bytes).unwrap();
    fs::set_permissions(&first.path, fs::Permissions::from_mode(0o400)).unwrap();
    batch.check().unwrap();
    let backup = first.dir.path().join("held-original");
    fs::rename(&first.path, &backup).unwrap();
    let mut replacement = OpenOptions::new()
        .create_new(true)
        .write(true)
        .mode(0o600)
        .custom_flags(0o400000)
        .open(&first.path)
        .unwrap();
    replacement.write_all(&first.bytes).unwrap();
    replacement
        .set_permissions(fs::Permissions::from_mode(0o400))
        .unwrap();
    drop(replacement);
    assert!(first.check_mode(0o400).is_err());
    fs::remove_file(&first.path).unwrap();
    fs::rename(&backup, &first.path).unwrap();
    batch.check().unwrap();
    fs::hard_link(&first.path, first.dir.path().join("alias")).unwrap();
    assert!(batch.check().is_err());
}
#[test]
#[ignore = "requires separate explicit approval for seven fixed original implicit owner normal-availability processes"]
fn fixed_original_own_o0_seven_implicit_threshold_cases_only() {
    assert_eq!(
        std::env::var("RABLE_FIXED_OWN_O0_IMPLICIT_THRESHOLD_ACCEPTANCE").as_deref(),
        Ok("approved-fixed-seven-implicit-threshold"),
        "fixed native test requires separate explicit opt-in"
    );
    let batch = Batch::stage().expect("all 546 original threshold model rows before any process");
    let statuses = batch
        .0
        .iter()
        .map(|o| run_once(&batch, o).expect("fixed original normal process"))
        .collect::<Vec<_>>();
    assert_eq!(statuses, [42, 11, 66, 65, 1, 1, 0]);
    batch.check().unwrap();
    eprintln!(
        "fixed own implicit threshold normal Linux statuses: {statuses:?}; IO stdout exactly [42]"
    );
}
