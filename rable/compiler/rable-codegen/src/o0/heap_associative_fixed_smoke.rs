//! Fixed private own Map/Set O0 normal-availability smoke. The only
//! child path is ignored and needs separate explicit opt-in. All 82 modeled
//! histories are checked against the original six retained linked files
//! before any permission transition. No denied-allocation physical sweep.
use super::{IMAGE_LIMIT, MAP, O_DIRECTORY, O_NOFOLLOW, R, SET, err, io};
use crate::o0::{
    asm::heap_associative::ObserverPlan, heap_associative_lower::SourceProof,
    heap_associative_reloc::HeapAssociativeObject,
};
use rable_logic::heap_map_proof;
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
const CASES: [(&str, usize, u8); 6] = [
    ("map-collision", 15, 93),
    ("map-peer", 15, 41),
    ("map-noop", 7, 0),
    ("map-full", 15, 81),
    ("set-collision", 15, 1),
    ("set-refill", 15, 1),
];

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
        return Err(err("exact held Map/Set identity/extent differs"));
    }
    let mut actual = vec![0; bytes.len()];
    file.read_exact_at(&mut actual, 0).map_err(io)?;
    if actual != bytes || Identity::of(&file.metadata().map_err(io)?) != id {
        return Err(err("exact held Map/Set bytes/identity changed"));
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
    descriptor: ObserverPlan,
}
impl Original {
    fn stage(case: usize, directory: &Path) -> R<Self> {
        let (name, _, _) = CASES
            .get(case)
            .copied()
            .ok_or_else(|| err("outside fixed associative catalog"))?;
        let path = directory.join(name);
        if case < MAP.len() {
            let proof = heap_map_proof::verify(MAP[case].1)
                .map_err(|why| format!("fixed own Map proof: {why:?}"))?;
            let c = HeapAssociativeObject::build(SourceProof::Map(&proof))?;
            let runtime = crate::buffer_link::compile_heap_map_runtime()?;
            Self::stage_original(case, path, &c, &runtime)
        } else {
            let index = case
                .checked_sub(MAP.len())
                .filter(|&n| n < SET.len())
                .ok_or_else(|| err("outside fixed Set catalog"))?;
            let proof = heap_map_proof::verify_set(SET[index].1)
                .map_err(|why| format!("fixed own Set proof: {why:?}"))?;
            let c = HeapAssociativeObject::build(SourceProof::Set(&proof))?;
            let runtime = crate::buffer_link::compile_heap_set_runtime()?;
            Self::stage_original(case, path, &c, &runtime)
        }
    }
    fn stage_original(
        case: usize,
        path: PathBuf,
        object: &HeapAssociativeObject<'_>,
        runtime: &[u8],
    ) -> R<Self> {
        object.validate_fixed_runtime(runtime)?;
        if fs::symlink_metadata(&path).is_ok() {
            return Err(err("fixed associative output unexpectedly exists"));
        }
        crate::link_parts(object.object(), Some(runtime), None, &path)?;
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
                "fixed associative original not one held private regular file",
            ));
        }
        let mut bytes = vec![0; id.len as usize];
        file.read_exact_at(&mut bytes, 0).map_err(io)?;
        let descriptor = match object.bind_linked_image(&bytes)? {
            ObserverPlan::Map(p) => ObserverPlan::Map(p.clone()),
            ObserverPlan::Set(p) => ObserverPlan::Set(p.clone()),
        };
        let original = Self {
            case,
            path,
            file,
            id,
            bytes,
            descriptor,
        };
        original.check(0o400)?;
        original.verify()?;
        original.check(0o400)?;
        Ok(original)
    }
    fn check(&self, mode: u32) -> R<()> {
        if self.id.mode & 0o7777 != 0o400 || !matches!(mode, 0o400 | 0o500) {
            return Err(err("fixed Map/Set invalid mode transition"));
        }
        let expected = self.id.with_mode(mode);
        let named = fs::symlink_metadata(&self.path).map_err(io)?;
        if !named.is_file() || Identity::of(&named) != expected {
            return Err(err("fixed Map/Set named inode differs"));
        }
        exact_bytes(&self.file, &self.bytes, expected)?;
        let reopened = OpenOptions::new()
            .read(true)
            .custom_flags(O_NOFOLLOW)
            .open(&self.path)
            .map_err(io)?;
        exact_bytes(&reopened, &self.bytes, expected)?;
        if Identity::of(&fs::symlink_metadata(&self.path).map_err(io)?) != expected {
            return Err(err("fixed Map/Set name changed during check"));
        }
        Ok(())
    }
    fn verify(&self) -> R<u8> {
        self.check(0o400)?;
        let (_, expected_histories, expected_status) = CASES[self.case];
        let facts = if self.case < MAP.len() {
            let proof = heap_map_proof::verify(MAP[self.case].1)
                .map_err(|why| format!("fixed own Map proof: {why:?}"))?;
            let object = HeapAssociativeObject::build(SourceProof::Map(&proof))?;
            let desc = object.bind_linked_image(&self.bytes)?;
            if desc != &self.descriptor {
                return Err(err("fixed Map original descriptor differs"));
            }
            let ObserverPlan::Map(plan) = desc else {
                return Err(err("fixed Map descriptor mode differs"));
            };
            crate::heap_map_gate::check_own_fixed_map(&proof, &self.bytes, plan, || {
                self.check(0o400)
            })?
        } else {
            let proof = heap_map_proof::verify_set(SET[self.case - MAP.len()].1)
                .map_err(|why| format!("fixed own Set proof: {why:?}"))?;
            let object = HeapAssociativeObject::build(SourceProof::Set(&proof))?;
            let desc = object.bind_linked_image(&self.bytes)?;
            if desc != &self.descriptor {
                return Err(err("fixed Set original descriptor differs"));
            }
            let ObserverPlan::Set(plan) = desc else {
                return Err(err("fixed Set descriptor mode differs"));
            };
            crate::heap_set_gate::check_own_fixed_set(&proof, &self.bytes, plan, || {
                self.check(0o400)
            })?
        };
        if facts != (expected_histories, expected_status) {
            return Err(err(
                "fixed associative original full/short history or normal exit differs",
            ));
        }
        self.check(0o400)?;
        Ok(expected_status)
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
            .prefix("rable-fixed-own-heap-associative-")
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
            return Err(err("fixed Map/Set original directory identity differs"));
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
            .map(|(name, _, _)| std::ffi::OsString::from(*name))
            .collect::<BTreeSet<_>>();
        if actual != expected || self.originals.len() != CASES.len() {
            return Err(err("fixed Map/Set complete catalog differs"));
        }
        let mut identities = BTreeSet::new();
        for (i, o) in self.originals.iter().enumerate() {
            if o.case != i || o.id.uid != self.id.uid || !identities.insert((o.id.dev, o.id.ino)) {
                return Err(err("fixed Map/Set original ordering/identity differs"));
            }
            o.check(0o400)?;
        }
        self.check_directory()
    }
}

// Sole physical path. All six originals preflight before any call here;
// re-verify the same original under all histories immediately before chmod.
fn retained_child(batch: &Batch, original: &Original) -> R<u8> {
    batch.check_directory()?;
    original.check(0o500)?;
    let fd = original.file.as_raw_fd();
    let cwd = batch.held.as_raw_fd();
    if fd < 3 || cwd < 3 || fd == cwd {
        return Err(err("fixed Map/Set held fd geometry differs"));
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
            return Err(err("fixed Map/Set deadline exceeded"));
        }
        match process.try_wait() {
            Ok(Some(s)) => {
                break s
                    .code()
                    .and_then(|n| u8::try_from(n).ok())
                    .ok_or_else(|| err("fixed Map/Set abnormal child exit"))?;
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
        .ok_or_else(|| err("fixed Map/Set stdout absent"))?
        .read(&mut byte)
        .map_err(io)?
        != 0
        || process
            .stderr
            .take()
            .ok_or_else(|| err("fixed Map/Set stderr absent"))?
            .read(&mut byte)
            .map_err(io)?
            != 0
    {
        return Err(err("fixed Map/Set unexpected stdout/stderr"));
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
            Err(err("fixed Map/Set physical exit differs from normal model"))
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
fn fixed_heap_associative_complete_original_preflight_no_launch() {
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
#[ignore = "requires separate explicit approval for six fixed own Map/Set normal-availability processes"]
fn fixed_original_own_o0_six_heap_associative_cases_only() {
    assert_eq!(
        std::env::var("RABLE_FIXED_OWN_O0_HEAP_ASSOCIATIVE_ACCEPTANCE").as_deref(),
        Ok("approved-fixed-six-heap-associative"),
        "fixed native test requires explicit opt-in"
    );
    let batch = Batch::stage().expect("all 82 original model histories must pass before any child");
    let mut statuses = Vec::new();
    for original in &batch.originals {
        statuses.push(
            run_original_once(&batch, original).expect("fixed original own Map/Set normal process"),
        );
    }
    assert_eq!(statuses, [93, 41, 0, 81, 1, 1]);
    batch.check().unwrap();
    eprintln!("fixed original own O0 Map/Set normal Linux exits: {statuses:?}");
}
