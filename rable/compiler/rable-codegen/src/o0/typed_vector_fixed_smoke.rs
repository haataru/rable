//! Fixed private own typed Vector O0 normal-availability smoke. The only
//! child path is ignored and needs separate explicit opt-in. All 36 modeled
//! histories are checked against the original four retained linked files
//! before any permission transition. No denied-allocation physical sweep.
use super::{FUEL, Fixture, IMAGE_LIMIT, R, compare, err, literal_check};
use crate::o0::{
    typed_resource_abi::{TypedProfile, TypedResourceAbi},
    typed_vector_reloc::TypedVectorObject,
};
use rable_logic::{
    prepare_composed_byte_graph, prepare_composed_typed_machine_layout, verify_sequence_module,
};
use rable_mir::owned_sequence as ir;
use rable_semantics::{
    ComposedTypedFixturePlan, ComposedTypedObservation, ResourceFixtureAllocation as A,
    model_closed_composed_typed_elf,
};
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
const CASES: [(&str, Fixture, u8); 4] = [
    ("record", Fixture::Record, 173),
    ("fresh", Fixture::Fresh, 181),
    ("nominal", Fixture::Nominal, 173),
    ("repeated", Fixture::Repeated, 173),
];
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
        return Err(err("exact held typed Vec identity/extent differs"));
    }
    let mut actual = vec![0; bytes.len()];
    file.read_exact_at(&mut actual, 0).map_err(io)?;
    if actual != bytes || Identity::of(&file.metadata().map_err(io)?) != id {
        return Err(err("exact held typed Vec bytes/identity changed"));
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
    descriptor: ComposedTypedFixturePlan,
}
impl Original {
    fn stage(case: usize, directory: &Path) -> R<Self> {
        let (name, kind, expected) = CASES
            .get(case)
            .copied()
            .ok_or_else(|| err("outside fixed typed Vec catalog"))?;
        let source = ir::lower_module(
            &rable_syntax::parse(&kind.source())
                .map_err(|why| format!("fixed typed Vec parse: {why:?}"))?,
        )
        .map_err(|why| format!("fixed typed Vec lower: {why:?}"))?;
        let proof = verify_sequence_module(&source)
            .map_err(|why| format!("fixed typed Vec proof: {why:?}"))?;
        let graph = prepare_composed_byte_graph(&proof)
            .map_err(|why| format!("fixed typed Vec byte graph: {why:?}"))?;
        let plan = prepare_composed_typed_machine_layout(&graph)
            .map_err(|why| format!("fixed typed Vec layout: {why:?}"))?;
        if plan.max_growth_responses() != kind.growth()
            || plan.capacity_limit() != 64
            || kind.code() != expected
        {
            return Err(err("fixed typed Vec proof catalog differs"));
        }
        let abi = TypedResourceAbi::new(TypedProfile::Vector(&plan))?;
        let object = TypedVectorObject::build(&abi)?;
        let runtime = crate::buffer_link::compile_buffer_runtime(false, false)?;
        object.validate_fixed_runtime(&runtime)?;
        let path = directory.join(name);
        if fs::symlink_metadata(&path).is_ok() {
            return Err(err("fixed typed Vec output unexpectedly exists"));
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
        if id.links != 1 || !(1..=IMAGE_LIMIT).contains(&id.len) || id.mode & 0o7777 != 0o400 {
            return Err(err(
                "fixed typed Vec original not one retained private regular file",
            ));
        }
        let mut bytes = vec![0; id.len as usize];
        file.read_exact_at(&mut bytes, 0).map_err(io)?;
        object.bind_linked_image(&bytes)?;
        let original = Self {
            case,
            path,
            file,
            id,
            bytes,
            descriptor: object.descriptor().clone(),
        };
        original.check(0o400)?;
        // Independent source+byte+machine equality on every full/short row,
        // including actual modeled allocation denial and exact exhaustion.
        original.verify()?;
        original.check(0o400)?;
        Ok(original)
    }
    fn check(&self, mode: u32) -> R<()> {
        if self.id.mode & 0o7777 != 0o400 || !matches!(mode, 0o400 | 0o500) {
            return Err(err("fixed typed Vec invalid mode transition"));
        }
        let expected = self.id.with_mode(mode);
        let named = fs::symlink_metadata(&self.path).map_err(io)?;
        if !named.is_file() || Identity::of(&named) != expected {
            return Err(err("fixed typed Vec named inode differs"));
        }
        exact_bytes(&self.file, &self.bytes, expected)?;
        let reopened = OpenOptions::new()
            .read(true)
            .custom_flags(O_NOFOLLOW)
            .open(&self.path)
            .map_err(io)?;
        exact_bytes(&reopened, &self.bytes, expected)?;
        if Identity::of(&fs::symlink_metadata(&self.path).map_err(io)?) != expected {
            return Err(err("fixed typed Vec name changed during check"));
        }
        Ok(())
    }
    fn observe(&self, schedule: &[A]) -> R<ComposedTypedObservation> {
        self.check(0o400)?;
        let result = model_closed_composed_typed_elf(&self.bytes, FUEL, &self.descriptor, schedule);
        self.check(0o400)?;
        result
    }
    fn verify(&self) -> R<u8> {
        let (_, kind, expected) = CASES[self.case];
        self.check(0o400)?;
        let module = ir::lower_module(
            &rable_syntax::parse(&kind.source())
                .map_err(|why| format!("fixed typed Vec parse: {why:?}"))?,
        )
        .map_err(|why| format!("fixed typed Vec lower: {why:?}"))?;
        let proof = verify_sequence_module(&module)
            .map_err(|why| format!("fixed typed Vec proof: {why:?}"))?;
        let graph = prepare_composed_byte_graph(&proof)
            .map_err(|why| format!("fixed typed Vec byte graph: {why:?}"))?;
        let plan = prepare_composed_typed_machine_layout(&graph)
            .map_err(|why| format!("fixed typed Vec layout: {why:?}"))?;
        let abi = TypedResourceAbi::new(TypedProfile::Vector(&plan))?;
        let object = TypedVectorObject::build(&abi)?;
        if object.descriptor() != &self.descriptor {
            return Err(err("fixed typed Vec exact original descriptor changed"));
        }
        object.bind_linked_image(&self.bytes)?;
        compare::check_descriptor(&plan, &self.descriptor).map_err(|e| e.to_string())?;
        let k = kind.growth();
        if plan.max_growth_responses() != k {
            return Err(err("fixed typed Vec response horizon differs"));
        }
        let normal = vec![A::Available; k];
        let facts = compare::compare_all(&plan, &self.descriptor, |schedule| {
            let actual = self.observe(schedule)?;
            literal_check(kind, schedule, &actual)?;
            Ok(actual)
        })
        .map_err(|e| e.to_string())?;
        if facts.len() != 1usize << k
            || !facts
                .iter()
                .any(|f| f.schedule == normal && f.status == expected)
        {
            return Err(err("fixed typed Vec normal allocation history absent"));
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
            .prefix("rable-fixed-own-typed-vec-")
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
            return Err(err("fixed typed Vec original directory identity differs"));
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
            return Err(err("fixed typed Vec complete catalog differs"));
        }
        let mut identities = BTreeSet::new();
        for (i, o) in self.originals.iter().enumerate() {
            if o.case != i || o.id.uid != self.id.uid || !identities.insert((o.id.dev, o.id.ino)) {
                return Err(err("fixed typed Vec original ordering/identity differs"));
            }
            o.check(0o400)?;
        }
        self.check_directory()
    }
}

// Sole physical path. All four originals preflight before any call here;
// re-verify the same original under all histories immediately before chmod.
fn retained_child(batch: &Batch, original: &Original) -> R<u8> {
    batch.check_directory()?;
    original.check(0o500)?;
    let fd = original.file.as_raw_fd();
    let cwd = batch.held.as_raw_fd();
    if fd < 3 || cwd < 3 || fd == cwd {
        return Err(err("fixed typed Vec held fd geometry differs"));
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
            return Err(err("fixed typed Vec deadline exceeded"));
        }
        match process.try_wait() {
            Ok(Some(s)) => {
                break s
                    .code()
                    .and_then(|n| u8::try_from(n).ok())
                    .ok_or_else(|| err("fixed typed Vec abnormal child exit"))?;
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
        .ok_or_else(|| err("fixed typed Vec stdout absent"))?
        .read(&mut byte)
        .map_err(io)?
        != 0
        || process
            .stderr
            .take()
            .ok_or_else(|| err("fixed typed Vec stderr absent"))?
            .read(&mut byte)
            .map_err(io)?
            != 0
    {
        return Err(err("fixed typed Vec unexpected stdout/stderr"));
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
                "fixed typed Vec physical exit differs from normal model",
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
fn fixed_typed_vector_complete_original_preflight_no_launch() {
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
#[ignore = "requires separate explicit approval for four fixed own typed Vector normal-availability processes"]
fn fixed_original_own_o0_four_typed_vector_cases_only() {
    assert_eq!(
        std::env::var("RABLE_FIXED_OWN_O0_TYPED_VECTOR_ACCEPTANCE").as_deref(),
        Ok("approved-fixed-four-typed-vector"),
        "fixed native test requires explicit opt-in"
    );
    let batch = Batch::stage().expect("all 36 original model histories must pass before any child");
    let mut statuses = Vec::new();
    for original in &batch.originals {
        statuses.push(
            run_original_once(&batch, original)
                .expect("fixed original own typed Vec normal process"),
        );
    }
    assert_eq!(statuses, [173, 181, 173, 173]);
    batch.check().unwrap();
    eprintln!("fixed original own O0 typed Vector normal Linux exits: {statuses:?}");
}
