//! Fixed private own borrowed iterator O0 normal-availability smoke. The only
//! child path is ignored and needs separate explicit opt-in. All 18 modeled
//! histories are checked against the original two retained linked files
//! before any permission transition. No denied-allocation physical sweep.
use super::{Candidate, Completion, HeapMapIteratorPlan, R, err};
use crate::typed_sequence_kernel::heap_map_fixture::{
    check_own_iterator_linked, own_iterator_source,
};
use rable_semantics::{
    HeapMapIteratorModelRun as Run, ResourceFixtureAllocation as A,
    map_iterator_comparison::{compare_iterator_catalog, compare_iterator_machine},
    model_closed_heap_map_iterator_elf_checked,
    resource_reference::ReserveResponse as Response,
};
const IMAGE_LIMIT: u64 = 16 * 1024 * 1024;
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
    path::{Path, PathBuf},
    process::{Command, Stdio},
    time::{Duration, Instant},
};
const CASES: [(&str, u8, usize, usize); 2] =
    [("collision-reborrow", 73, 1, 3), ("peer-growth", 1, 3, 15)];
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
    fn with_mode(self, mode: u32) -> Self {
        Self {
            mode: (self.mode & !0o7777) | mode,
            ..self
        }
    }
}
fn exact_bytes(file: &File, bytes: &[u8], id: Identity) -> R<()> {
    if !(1..=IMAGE_LIMIT).contains(&id.len)
        || id.len != bytes.len() as u64
        || Identity::of(&file.metadata().map_err(io)?) != id
    {
        return Err(err("exact held borrowed iterator identity/extent differs"));
    }
    let mut actual = vec![0; bytes.len()];
    file.read_exact_at(&mut actual, 0).map_err(io)?;
    if actual != bytes || Identity::of(&file.metadata().map_err(io)?) != id {
        return Err(err("exact held borrowed iterator bytes/identity changed"));
    }
    Ok(())
}

/// Separate fixed original type: no conversion from the model-only Retained
/// or general build artifacts. Direct original linker output, held read-only.
struct Original {
    case: usize,
    path: PathBuf,
    file: File,
    id: Identity,
    bytes: Vec<u8>,
    descriptor: HeapMapIteratorPlan,
}
impl Original {
    fn stage(case: usize, directory: &Path) -> R<Self> {
        let (name, _, _, _) = *CASES
            .get(case)
            .ok_or_else(|| err("outside fixed iterator catalog"))?;
        let proof = own_iterator_source(case)?;
        let candidate = Candidate::build(&proof)?;
        let runtime = crate::buffer_link::compile_heap_map_iterator_runtime()?;
        candidate.check(&proof)?;
        crate::buffer_link::validate_own_iterator_runtime(&runtime)?;
        let path = directory.join(name);
        if !matches!(fs::symlink_metadata(&path),Err(e) if e.kind()==std::io::ErrorKind::NotFound) {
            return Err(err("unexpected fixed iterator output"));
        }
        crate::link_parts(candidate.object.bytes(), Some(&runtime), None, &path)?;
        let file = OpenOptions::new()
            .read(true)
            .custom_flags(O_NOFOLLOW)
            .open(&path)
            .map_err(io)?;
        file.set_permissions(fs::Permissions::from_mode(0o400))
            .map_err(io)?;
        let id = Identity::of(&file.metadata().map_err(io)?);
        if id.links != 1 || !(1..=IMAGE_LIMIT).contains(&id.len) || id.mode & 0o7777 != 0o400 {
            return Err(err(
                "fixed iterator original not one retained private regular file",
            ));
        }
        let mut bytes = vec![0; id.len as usize];
        file.read_exact_at(&mut bytes, 0).map_err(io)?;
        check_own_iterator_linked(&candidate.body.bytes, &candidate.body.plan, &bytes)?;
        let original = Self {
            case,
            path,
            file,
            id,
            bytes,
            descriptor: candidate.body.plan.clone(),
        };
        original.check(0o400)?;
        original.verify()?;
        original.check(0o400)?;
        Ok(original)
    }
    fn check(&self, mode: u32) -> R<()> {
        if self.id.mode & 0o7777 != 0o400 || !matches!(mode, 0o400 | 0o500) {
            return Err(err("fixed borrowed iterator invalid mode transition"));
        }
        let expected = self.id.with_mode(mode);
        let named = fs::symlink_metadata(&self.path).map_err(io)?;
        if !named.is_file() || Identity::of(&named) != expected {
            return Err(err("fixed borrowed iterator named inode differs"));
        }
        exact_bytes(&self.file, &self.bytes, expected)?;
        let reopened = OpenOptions::new()
            .read(true)
            .custom_flags(O_NOFOLLOW)
            .open(&self.path)
            .map_err(io)?;
        exact_bytes(&reopened, &self.bytes, expected)?;
        if Identity::of(&fs::symlink_metadata(&self.path).map_err(io)?) != expected {
            return Err(err("fixed borrowed iterator name changed during check"));
        }
        Ok(())
    }
    fn verify(&self) -> R<u8> {
        let (_, expected, k, histories) = CASES[self.case];
        self.check(0o400)?;
        let proof = own_iterator_source(self.case)?;
        let c = Candidate::build(&proof)?;
        if c.body.plan != self.descriptor {
            return Err(err("fixed iterator exact original descriptor changed"));
        }
        check_own_iterator_linked(&c.body.bytes, &self.descriptor, &self.bytes)?;
        compare_iterator_catalog(proof.graph(), &self.descriptor)
            .map_err(|why| format!("fixed iterator catalog: {why:?}"))?;
        let mut count = (0, 0);
        let mut normal = 0;
        for (history, reference) in proof.histories().iter().zip(proof.references()) {
            self.check(0o400)?;
            let schedule: Vec<_> = history
                .responses
                .iter()
                .map(|r| match r {
                    Response::Available => A::Available,
                    Response::Denied => A::Denied,
                })
                .collect();
            let actual = model_closed_heap_map_iterator_elf_checked(
                &self.bytes,
                1_000_000,
                &self.descriptor,
                &schedule,
            )?;
            let returned = match history.completion {
                Completion::Returned(v) => Some(v),
                Completion::MissingResponse { .. } => None,
            };
            compare_iterator_machine(
                proof.graph(),
                &history.responses,
                reference,
                returned,
                &self.descriptor,
                &actual,
            )
            .map_err(|why| format!("fixed iterator machine compare: {why:?}"))?;
            match actual {
                Run::Complete(actual) => {
                    if history.responses.len() != k
                        || actual.allocations_consumed != k
                        || actual.unused_allocations != 0
                    {
                        return Err(err("fixed iterator response horizon differs"));
                    }
                    let v = returned.ok_or_else(|| err("complete history missing return"))?;
                    let word = proof
                        .graph()
                        .return_kind()
                        .encode(v)
                        .map_err(|_| err("fixed iterator original typed result"))?;
                    if actual.elf.exit_arg != word {
                        return Err(err("fixed iterator full exit value differs"));
                    }
                    if schedule.iter().all(|r| *r == A::Available) {
                        if actual.elf.exit != expected {
                            return Err(err("fixed normal iterator status differs"));
                        }
                        normal += 1;
                    }
                    count.0 += 1;
                }
                Run::MissingResponse(actual) => {
                    if history.responses.len() >= k
                        || actual.allocations_consumed != history.responses.len()
                    {
                        return Err(err("fixed iterator missing-response history differs"));
                    }
                    count.1 += 1;
                }
            }
            self.check(0o400)?;
        }
        if normal != 1 || count != (1 << k, (1 << k) - 1) || count.0 + count.1 != histories {
            return Err(err("fixed iterator history coverage incomplete"));
        }
        self.check(0o400)?;
        Ok(expected)
    }
}

struct Batch {
    dir: tempfile::TempDir,
    held: File,
    id: Identity,
    originals: Vec<Original>,
}
impl Batch {
    fn stage() -> R<Self> {
        let dir = tempfile::Builder::new()
            .prefix("rable-fixed-own-borrowed-iterator-")
            .permissions(fs::Permissions::from_mode(0o700))
            .tempdir()
            .map_err(io)?;
        let held = OpenOptions::new()
            .read(true)
            .custom_flags(O_NOFOLLOW | O_DIRECTORY)
            .open(dir.path())
            .map_err(io)?;
        let mut originals = Vec::new();
        for case in 0..CASES.len() {
            originals.push(Original::stage(case, dir.path())?);
        }
        let id = Identity::of(&held.metadata().map_err(io)?);
        let batch = Self {
            dir,
            held,
            id,
            originals,
        };
        batch.check()?;
        Ok(batch)
    }
    fn check_directory(&self) -> R<()> {
        let named = fs::symlink_metadata(self.dir.path()).map_err(io)?;
        if !named.is_dir()
            || self.id.mode & 0o7777 != 0o700
            || Identity::of(&named) != self.id
            || Identity::of(&self.held.metadata().map_err(io)?) != self.id
        {
            return Err(err(
                "fixed borrowed iterator original directory identity differs",
            ));
        }
        Ok(())
    }
    fn check(&self) -> R<()> {
        self.check_directory()?;
        let actual = fs::read_dir(self.dir.path())
            .map_err(io)?
            .map(|e| e.map(|e| e.file_name()))
            .collect::<Result<BTreeSet<_>, _>>()
            .map_err(io)?;
        let expected = CASES
            .iter()
            .map(|(name, _, _, _)| std::ffi::OsString::from(*name))
            .collect::<BTreeSet<_>>();
        if actual != expected || self.originals.len() != CASES.len() {
            return Err(err("fixed borrowed iterator complete catalog differs"));
        }
        let mut identities = BTreeSet::new();
        for (i, o) in self.originals.iter().enumerate() {
            if o.case != i || o.id.uid != self.id.uid || !identities.insert((o.id.dev, o.id.ino)) {
                return Err(err(
                    "fixed borrowed iterator original ordering/identity differs",
                ));
            }
            o.check(0o400)?;
        }
        self.check_directory()
    }
}

// Sole physical path. Both originals preflight before any call here;
// re-verify the same original under all histories immediately before chmod.
fn retained_child(batch: &Batch, original: &Original) -> R<u8> {
    batch.check_directory()?;
    original.check(0o500)?;
    let fd = original.file.as_raw_fd();
    let cwd = batch.held.as_raw_fd();
    if fd < 3 || cwd < 3 || fd == cwd {
        return Err(err("fixed borrowed iterator held fd geometry differs"));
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
    // SAFETY: Linux x86-64 child-only async-signal-safe calls. The held
    // exact source-bound file and directory were authenticated above.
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
            return Err(err("fixed borrowed iterator deadline exceeded"));
        }
        match process.try_wait() {
            Ok(Some(s)) => {
                break s
                    .code()
                    .and_then(|n| u8::try_from(n).ok())
                    .ok_or_else(|| err("fixed borrowed iterator abnormal child exit"))?;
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
        .ok_or_else(|| err("fixed borrowed iterator stdout absent"))?
        .read(&mut byte)
        .map_err(io)?
        != 0
        || process
            .stderr
            .take()
            .ok_or_else(|| err("fixed borrowed iterator stderr absent"))?
            .read(&mut byte)
            .map_err(io)?
            != 0
    {
        return Err(err("fixed borrowed iterator unexpected stdout/stderr"));
    }
    batch.check_directory()?;
    original.check(0o500)?;
    Ok(status)
}
fn run_original_once(batch: &Batch, original: &Original) -> R<u8> {
    batch.check()?;
    let expected = original.verify()?;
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
    let result = retained_child(batch, original).and_then(|actual| {
        if actual == expected {
            Ok(actual)
        } else {
            Err(err(
                "fixed borrowed iterator physical exit differs from normal model",
            ))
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
fn fixed_iterator_complete_original_preflight_no_launch() {
    let batch = Batch::stage().unwrap();
    batch.check().unwrap();
    let first = &batch.originals[0];
    assert!(first.check(0o500).is_err());
    let mut different = first.bytes.clone();
    different[0] ^= 1;
    fs::set_permissions(&first.path, fs::Permissions::from_mode(0o600)).unwrap();
    fs::write(&first.path, &different).unwrap();
    fs::set_permissions(&first.path, fs::Permissions::from_mode(0o400)).unwrap();
    assert!(first.check(0o400).is_err());
    fs::set_permissions(&first.path, fs::Permissions::from_mode(0o600)).unwrap();
    fs::write(&first.path, &first.bytes).unwrap();
    fs::set_permissions(&first.path, fs::Permissions::from_mode(0o400)).unwrap();
    batch.check().unwrap();
    let backup = batch.dir.path().join("original-held");
    fs::rename(&first.path, &backup).unwrap();
    let mut replacement = OpenOptions::new()
        .create_new(true)
        .write(true)
        .mode(0o600)
        .custom_flags(O_NOFOLLOW)
        .open(&first.path)
        .unwrap();
    replacement.write_all(&first.bytes).unwrap();
    replacement
        .set_permissions(fs::Permissions::from_mode(0o400))
        .unwrap();
    drop(replacement);
    assert!(first.check(0o400).is_err());
    fs::remove_file(&first.path).unwrap();
    fs::rename(&backup, &first.path).unwrap();
    batch.check().unwrap();
    fs::hard_link(&first.path, batch.dir.path().join("alias")).unwrap();
    assert!(first.check(0o400).is_err());
    assert!(batch.check().is_err());
}

#[test]
#[ignore = "requires separate explicit approval for two fixed own borrowed iterator normal-availability processes"]
fn fixed_original_own_o0_two_iterator_cases_only() {
    assert_eq!(
        std::env::var("RABLE_FIXED_OWN_O0_ITERATOR_ACCEPTANCE").as_deref(),
        Ok("approved-fixed-two-borrowed-iterator"),
        "fixed native test requires explicit opt-in"
    );
    let batch = Batch::stage().expect("all 18 original model histories must pass before any child");
    let mut statuses = Vec::new();
    for original in &batch.originals {
        statuses.push(
            run_original_once(&batch, original)
                .expect("fixed original own borrowed iterator normal process"),
        );
    }
    assert_eq!(statuses, [73, 1]);
    batch.check().unwrap();
    eprintln!("fixed original own O0 borrowed iterator normal Linux exits: {statuses:?}");
}
