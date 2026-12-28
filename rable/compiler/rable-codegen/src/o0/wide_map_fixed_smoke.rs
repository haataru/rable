//! Fixed private own O0 larger/typed Map normal smoke. Only nine original
//! physical-profile sources; dense256 and ordinary4096 remain model-only.
//! All 111 histories on held originals pass before an optional normal-only
//! process path. The default test never grants executable permission.
use super::{IMAGE_LIMIT, O_DIRECTORY, O_NOFOLLOW, R, err, io};
use crate::o0::{wide_map_abi::Proof, wide_map_reloc::WideMapObject};
use rable_logic::heap_map_proof::{self, VerifiedHeapMap, VerifiedTypedHeapMap};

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
const CASES: [(&str, usize, u8); 9] = [
    ("wide_collision16", 7, 116),
    ("wide_grow64", 15, 211),
    ("wide_peer64", 15, 77),
    ("wide_collision256", 15, 105),
    ("wide_peer256", 15, 77),
    ("wide_rehash4096", 7, 1),
    ("wide_peer4096", 7, 77),
    ("typed_i16_bool_peer", 15, 1),
    ("typed_u8_i16_peer", 15, 73),
];

enum OriginalProof {
    Legacy(VerifiedHeapMap),
    Typed(VerifiedTypedHeapMap),
}
impl OriginalProof {
    fn original(case: usize) -> R<Self> {
        let (name, count, status) = *CASES
            .get(case)
            .ok_or_else(|| err("outside fixed wide Map catalog"))?;
        if case < 7 {
            let (_, source, tier, n, exit) = crate::heap_map_gate::own_wide_map_catalog()
                .into_iter()
                .find(|f| f.0 == name)
                .ok_or_else(|| err("fixed wide Map source absent"))?;
            if (n, exit) != (count, status) {
                return Err(err("fixed wide Map literal catalog differs"));
            }
            Ok(Self::Legacy(
                heap_map_proof::verify_with_tier(source, tier)
                    .map_err(|why| err(&format!("fixed wide Map proof: {why:?}")))?,
            ))
        } else {
            let (_, source, n, exit) = crate::typed_heap_map_gate::own_typed_map_catalog()
                .into_iter()
                .find(|f| f.0 == name)
                .ok_or_else(|| err("fixed typed Map source absent"))?;
            if (n, exit) != (count, status) {
                return Err(err("fixed typed Map literal catalog differs"));
            }
            Ok(Self::Typed(heap_map_proof::verify_typed(source).map_err(
                |why| err(&format!("fixed typed Map proof: {why:?}")),
            )?))
        }
    }
    fn proof(&self) -> Proof<'_> {
        match self {
            Self::Legacy(p) => Proof::Legacy(p),
            Self::Typed(p) => Proof::Typed(p),
        }
    }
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
        return Err(err("exact held wide Map identity/extent differs"));
    }
    let mut actual = vec![0; bytes.len()];
    file.read_exact_at(&mut actual, 0).map_err(io)?;
    if actual != bytes || Identity::of(&file.metadata().map_err(io)?) != id {
        return Err(err("exact held wide Map bytes/identity changed"));
    }
    Ok(())
}

/// Physical-profile originals are staged directly from the exact selected
/// source proof, never converted from a model-only artifact. The original
/// proof and image remain held together through every preflight.
struct Original {
    case: usize,
    path: PathBuf,
    file: File,
    id: Identity,
    bytes: Vec<u8>,
    descriptor: rable_semantics::HeapMapPlan,
    proof: OriginalProof,
}
impl Original {
    fn stage(case: usize, directory: &Path) -> R<Self> {
        let (name, _, _) = *CASES
            .get(case)
            .ok_or_else(|| err("outside fixed wide Map catalog"))?;
        let path = directory.join(name);
        let proof = OriginalProof::original(case)?;
        let object = WideMapObject::build(proof.proof())?;
        let runtime = crate::buffer_link::compile_heap_map_runtime_tier(object.runtime().tier)?;
        object.validate_fixed_runtime(&runtime)?;
        if !matches!(fs::symlink_metadata(&path),Err(e) if e.kind()==std::io::ErrorKind::NotFound) {
            return Err(err("fixed wide Map output unexpectedly exists"));
        }
        crate::link_parts(object.object(), Some(&runtime), None, &path)?;
        let file = OpenOptions::new()
            .read(true)
            .custom_flags(O_NOFOLLOW)
            .open(&path)
            .map_err(io)?;
        file.set_permissions(fs::Permissions::from_mode(0o400))
            .map_err(io)?;
        let id = Identity::of(&file.metadata().map_err(io)?);
        if !file.metadata().map_err(io)?.is_file()
            || id.links != 1
            || !(1..=IMAGE_LIMIT).contains(&id.len)
            || id.mode & 0o7777 != 0o400
        {
            return Err(err(
                "fixed wide Map original is not one private regular file",
            ));
        }
        let mut bytes = vec![0; id.len as usize];
        file.read_exact_at(&mut bytes, 0).map_err(io)?;
        let descriptor = object.bind_linked_image(&bytes)?.clone();
        // Drop the temporary object; the exact original proof stays owned.
        drop(object);
        let a = Self {
            case,
            path,
            file,
            id,
            bytes,
            descriptor,
            proof,
        };
        a.check(0o400)?;
        a.verify()?;
        a.check(0o400)?;
        Ok(a)
    }
    fn check(&self, mode: u32) -> R<()> {
        if self.id.mode & 0o7777 != 0o400 || !matches!(mode, 0o400 | 0o500) {
            return Err(err("fixed wide Map invalid mode transition"));
        }
        let expected = self.id.with_mode(mode);
        let named = fs::symlink_metadata(&self.path).map_err(io)?;
        if !named.is_file() || Identity::of(&named) != expected {
            return Err(err("fixed wide Map named inode differs"));
        }
        exact_bytes(&self.file, &self.bytes, expected)?;
        let reopened = OpenOptions::new()
            .read(true)
            .custom_flags(O_NOFOLLOW)
            .open(&self.path)
            .map_err(io)?;
        exact_bytes(&reopened, &self.bytes, expected)?;
        if Identity::of(&fs::symlink_metadata(&self.path).map_err(io)?) != expected {
            return Err(err("fixed wide Map name changed during check"));
        }
        Ok(())
    }
    fn verify(&self) -> R<u8> {
        self.check(0o400)?;
        let (_, n, expected) = CASES[self.case];
        let object = WideMapObject::build(self.proof.proof())?;
        let plan = object.bind_linked_image(&self.bytes)?;
        if plan != &self.descriptor {
            return Err(err("fixed wide Map exact original descriptor differs"));
        }
        let checked = match &self.proof {
            OriginalProof::Legacy(p) => {
                crate::heap_map_gate::check_own_fixed_wide_map(p, &self.bytes, plan, || {
                    self.check(0o400)
                })?
            }
            OriginalProof::Typed(p) => {
                crate::typed_heap_map_gate::check_own_fixed_typed_map(p, &self.bytes, plan, || {
                    self.check(0o400)
                })?
            }
        };
        if checked != (n, expected) {
            return Err(err("fixed wide Map original history count/status differs"));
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
            .prefix("rable-fixed-own-wide-map-")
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
            return Err(err("fixed wide Map original directory identity differs"));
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
            return Err(err("fixed wide Map complete catalog differs"));
        }
        let mut identities = BTreeSet::new();
        for (i, o) in self.originals.iter().enumerate() {
            if o.case != i || o.id.uid != self.id.uid || !identities.insert((o.id.dev, o.id.ino)) {
                return Err(err("fixed wide Map original ordering/identity differs"));
            }
            o.check(0o400)?;
        }
        self.check_directory()
    }
}

// Sole physical path. All nine originals preflight before any call here;
// re-verify the same original under all histories immediately before chmod.
fn retained_child(batch: &Batch, original: &Original) -> R<u8> {
    batch.check_directory()?;
    original.check(0o500)?;
    let fd = original.file.as_raw_fd();
    let cwd = batch.held.as_raw_fd();
    if fd < 3 || cwd < 3 || fd == cwd {
        return Err(err("fixed wide Map held fd geometry differs"));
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
            return Err(err("fixed wide Map deadline exceeded"));
        }
        match process.try_wait() {
            Ok(Some(s)) => {
                break s
                    .code()
                    .and_then(|n| u8::try_from(n).ok())
                    .ok_or_else(|| err("fixed wide Map abnormal child exit"))?;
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
        .ok_or_else(|| err("fixed wide Map stdout absent"))?
        .read(&mut byte)
        .map_err(io)?
        != 0
        || process
            .stderr
            .take()
            .ok_or_else(|| err("fixed wide Map stderr absent"))?
            .read(&mut byte)
            .map_err(io)?
            != 0
    {
        return Err(err("fixed wide Map unexpected stdout/stderr"));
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
                "fixed wide Map physical exit differs from normal model",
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
fn fixed_wide_map_complete_original_preflight_no_launch() {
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
#[ignore = "requires separate explicit approval for nine fixed own tiered/typed Map normal-availability processes"]
fn fixed_original_own_o0_nine_wide_map_cases_only() {
    assert_eq!(
        std::env::var("RABLE_FIXED_OWN_O0_WIDE_MAP_ACCEPTANCE").as_deref(),
        Ok("approved-fixed-nine-wide-map"),
        "fixed native test requires explicit opt-in"
    );
    let batch =
        Batch::stage().expect("all 111 original model histories must pass before any child");
    let mut statuses = Vec::new();
    for original in &batch.originals {
        statuses.push(
            run_original_once(&batch, original)
                .expect("fixed original own wide Map normal process"),
        );
    }
    assert_eq!(statuses, [116, 211, 77, 105, 77, 1, 77, 1, 73]);
    batch.check().unwrap();
    eprintln!("fixed original own O0 wide Map normal Linux exits: {statuses:?}");
}
