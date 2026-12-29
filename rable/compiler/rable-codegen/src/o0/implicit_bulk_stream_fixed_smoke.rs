//! Single unique opt-in for four fixed normal bulk stream processes.
//! All 43 original exact linked-model rows precede any execution permission.
//! Fixed private ordinary stdin files only, exact original retained image,
//! no arbitrary args/paths or physical denial/missing/malformed sweep.
use super::{
    Candidate, FUEL, IMAGE_LIMIT, Identity, R, Retained, actual_reply, compare, err, io,
    model_linux_bulk_stream_elf, read_errors, reference_rows,
};
use rable_logic::VerifiedBulkStreamLoop;
use rable_semantics::{
    BulkStreamPolicy,
    bulk_stream_reference::{Completion, Exit, Incomplete, ResponseKind},
    byte_vec::ReserveOutcome,
};
use std::{
    collections::BTreeSet,
    fs::{self, File, OpenOptions},
    io::{Read, Seek, Write},
    os::{
        fd::AsRawFd,
        unix::{
            fs::{FileExt, OpenOptionsExt, PermissionsExt},
            process::CommandExt,
        },
    },
    process::{Command, Stdio},
    time::{Duration, Instant},
};
#[derive(Clone, Copy)]
struct Case {
    bound: u64,
    status: u8,
    input_used: u64,
    eof: bool,
    rows: (usize, usize, usize),
}
const CASES: [Case; 4] = [
    Case {
        bound: 0,
        status: 0,
        input_used: 0,
        eof: false,
        rows: (2, 0, 0),
    },
    Case {
        bound: 1,
        status: 1,
        input_used: 1,
        eof: false,
        rows: (4, 1, 2),
    },
    Case {
        bound: 17,
        status: 1,
        input_used: 1,
        eof: true,
        rows: (7, 2, 2),
    },
    Case {
        bound: 4096,
        status: 0,
        input_used: 4096,
        eof: false,
        rows: (15, 6, 2),
    },
];
impl Case {
    fn prefix(self) -> Vec<u8> {
        (0..self.input_used as usize)
            .map(|i| [0, 255, 42, 128, 17, 1, 254][i % 7])
            .collect()
    }
    fn input(self) -> Vec<u8> {
        let mut b = self.prefix();
        if !self.eof {
            b.push(73);
        }
        b
    }
    fn completed(self) -> Vec<(ResponseKind, u64, Vec<u8>)> {
        let mut r = vec![];
        if self.input_used > 0 {
            r.push((ResponseKind::Data, self.bound, self.prefix()));
        }
        if self.eof {
            r.push((ResponseKind::Eof, self.bound - self.input_used, vec![]));
        }
        r
    }
    fn proof(self) -> R<VerifiedBulkStreamLoop> {
        const SOURCE: &str =
            include_str!("../../../rable-mir/tests/fixtures/byte-buffer/bulk-stream-loop.rb");
        let ast = rable_syntax::parse(&SOURCE.replace("4096", &self.bound.to_string()))
            .map_err(|why| format!("fixed source parser: {why:?}"))?;
        let source = rable_mir::bulk_stream_loop::lower_source(&ast)
            .map_err(|why| format!("fixed source lower: {why:?}"))?;
        rable_logic::verify_bounded_bulk_stream(&source)
            .map_err(|why| format!("fixed original proof: {why:?}"))
    }
}
struct Input {
    dir: tempfile::TempDir,
    held_dir: File,
    dir_id: Identity,
    path: std::path::PathBuf,
    file: File,
    id: Identity,
    bytes: Vec<u8>,
}
impl Input {
    fn stage(case: Case) -> R<Self> {
        let dir = tempfile::Builder::new()
            .prefix("rable-fixed-stream-input-")
            .permissions(fs::Permissions::from_mode(0o700))
            .tempdir()
            .map_err(io)?;
        let held_dir = OpenOptions::new()
            .read(true)
            .custom_flags(0o200000 | 0o400000)
            .open(dir.path())
            .map_err(io)?;
        let path = dir.path().join("input");
        let bytes = case.input();
        let mut f = OpenOptions::new()
            .create_new(true)
            .write(true)
            .mode(0o600)
            .custom_flags(0o400000)
            .open(&path)
            .map_err(io)?;
        f.write_all(&bytes).map_err(io)?;
        f.set_permissions(fs::Permissions::from_mode(0o400))
            .map_err(io)?;
        let id = Identity::of(&f.metadata().map_err(io)?);
        drop(f);
        let file = OpenOptions::new()
            .read(true)
            .custom_flags(0o400000)
            .open(&path)
            .map_err(io)?;
        let dir_id = Identity::of(&held_dir.metadata().map_err(io)?);
        let this = Self {
            dir,
            held_dir,
            dir_id,
            path,
            file,
            id,
            bytes,
        };
        this.check()?;
        if this.offset()? != 0 {
            return Err(err("fixed input initial offset"));
        }
        Ok(this)
    }
    fn offset(&self) -> R<u64> {
        let mut f = &self.file;
        f.stream_position().map_err(io)
    }
    fn check(&self) -> R<()> {
        let dir = self.held_dir.metadata().map_err(io)?;
        let named_dir = fs::symlink_metadata(self.dir.path()).map_err(io)?;
        let held = self.file.metadata().map_err(io)?;
        let named = fs::symlink_metadata(&self.path).map_err(io)?;
        if !dir.is_dir()
            || !named_dir.is_dir()
            || Identity::of(&dir) != self.dir_id
            || Identity::of(&named_dir) != self.dir_id
            || self.dir_id.mode & 0o7777 != 0o700
            || !held.is_file()
            || !named.is_file()
            || Identity::of(&held) != self.id
            || Identity::of(&named) != self.id
            || self.id.mode & 0o7777 != 0o400
            || self.id.uid != self.dir_id.uid
            || self.id.links != 1
            || self.id.len != self.bytes.len() as u64
        {
            return Err(err("fixed input original inode/mode/extent differs"));
        }
        let mut stored = vec![0; self.bytes.len()];
        self.file.read_exact_at(&mut stored, 0).map_err(io)?;
        if stored != self.bytes {
            return Err(err("fixed input original bytes differ"));
        }
        let inventory = fs::read_dir(self.dir.path())
            .map_err(io)?
            .map(|e| e.map(|e| e.file_name()))
            .collect::<Result<BTreeSet<_>, _>>()
            .map_err(io)?;
        if inventory != [std::ffi::OsString::from("input")].into() {
            return Err(err("fixed input inventory differs"));
        }
        Ok(())
    }
}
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
    input: Input,
}
impl Original {
    fn stage(index: usize) -> R<Self> {
        let case = *CASES
            .get(index)
            .ok_or_else(|| err("outside fixed stream smoke catalog"))?;
        let proof = case.proof()?;
        let c = Candidate::build(&proof)?;
        let runtime = crate::buffer_link::compile_stream_runtime()?;
        let image = Retained::link(&c, &runtime)?;
        let input = Input::stage(case)?;
        let o = Self {
            case: index,
            image,
            input,
        };
        o.verify()?;
        Ok(o)
    }
    fn verify(&self) -> R<u8> {
        let case = CASES[self.case];
        self.image.check_mode(0o400)?;
        self.input.check()?;
        if self.input.bytes != case.input() {
            return Err(err("fixed input detached literal"));
        }
        let proof = case.proof()?;
        let c = Candidate::build(&proof)?;
        c.bind_linked_image(&self.image.bytes)?;
        let errors = read_errors(&self.image.bytes)?;
        let mut counts = (0, 0, 0);
        let mut normal = 0;
        for row in reference_rows(&proof)? {
            self.image.check_mode(0o400)?;
            let reads: Vec<_> = row.replies.iter().map(actual_reply).collect();
            let actual = model_linux_bulk_stream_elf(
                &self.image.bytes,
                FUEL,
                BulkStreamPolicy {
                    reads: &reads,
                    max_bytes: case.bound,
                    allow_mmap_at_most: if row.reserve == ReserveOutcome::Available {
                        case.bound
                    } else {
                        0
                    },
                },
            );
            compare(&row, &actual, &errors)?;
            match actual {
                Ok(observed) => {
                    counts.0 += 1;
                    if row.reserve == ReserveOutcome::Available
                        && row.report.completion
                            == Completion::Returned(if case.eof {
                                Exit::Eof
                            } else {
                                Exit::BoundReached
                            })
                        && row
                            .report
                            .reads
                            .iter()
                            .map(|r| (r.response, r.requested, r.bytes.clone()))
                            .collect::<Vec<_>>()
                            == case.completed()
                    {
                        if observed.elf.exit_arg != case.input_used
                            || observed.elf.exit != case.status
                            || observed.total != case.input_used
                        {
                            return Err(err("fixed normal bulk full result/read count differs"));
                        }
                        normal += 1;
                    }
                }
                Err(_)
                    if matches!(
                        row.report.completion,
                        Completion::Incomplete(Incomplete::MissingReadResponse)
                    ) =>
                {
                    counts.1 += 1
                }
                Err(_) => counts.2 += 1,
            }
            self.image.check_mode(0o400)?;
        }
        if counts != case.rows || normal != 1 {
            return Err(err("fixed normal row/full catalog cardinality differs"));
        }
        c.bind_linked_image(&self.image.bytes)?;
        self.input.check()?;
        Ok(case.status)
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
                || !ids.insert((o.input.id.dev, o.input.id.ino))
                || !dirs.insert((o.input.dir_id.dev, o.input.dir_id.ino))
            {
                return Err(err("fixed source order or alias differs"));
            }
            o.image.check_mode(0o400)?;
            o.input.check()?;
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
    o.input.check()?;
    if o.input.offset()? != 0 {
        return Err(err("fixed input consumed before process"));
    }
    let input = o.input.file.try_clone().map_err(io)?;
    let mut command = Command::new(format!("/proc/self/fd/{fd}"));
    command
        .env_clear()
        .stdin(Stdio::from(input))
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
        || !out.is_empty()
    {
        return Err(err("fixed actual stdout or stderr differs"));
    }
    x.check_mode(0o500)?;
    o.input.check()?;
    if o.input.offset()? != CASES[o.case].input_used {
        return Err(err("fixed actual input offset differs"));
    }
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
fn fixed_original_bulk_stream_complete_preflight_no_launch() {
    let batch = Batch::stage().unwrap();
    batch.check().unwrap();
    let first = &batch.0[0].image;
    for o in &batch.0 {
        assert_eq!(o.input.offset().unwrap(), 0);
    }
    let fixture = &batch.0[0].input;
    let backup = fixture.dir.path().join("held-input");
    fs::rename(&fixture.path, &backup).unwrap();
    fs::write(&fixture.path, &fixture.bytes).unwrap();
    fs::set_permissions(&fixture.path, fs::Permissions::from_mode(0o400)).unwrap();
    assert!(fixture.check().is_err());
    fs::remove_file(&fixture.path).unwrap();
    fs::rename(&backup, &fixture.path).unwrap();
    fixture.check().unwrap();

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
#[ignore = "requires separate explicit approval for four fixed original bulk StreamLoop processes"]
fn fixed_original_own_o0_four_bulk_stream_cases_only() {
    assert_eq!(
        std::env::var("RABLE_FIXED_OWN_O0_BULK_STREAM_ACCEPTANCE").as_deref(),
        Ok("approved-fixed-four-bulk-stream"),
        "fixed native test requires separate explicit opt-in"
    );
    let batch = Batch::stage().expect("full 43 original model rows before any process");
    let statuses = batch
        .0
        .iter()
        .map(|o| run_once(&batch, o).expect("fixed original normal process"))
        .collect::<Vec<_>>();
    assert_eq!(statuses, [0, 1, 1, 0]);
    let offsets = batch
        .0
        .iter()
        .map(|o| o.input.offset().unwrap())
        .collect::<Vec<_>>();
    assert_eq!(offsets, [0, 1, 1, 4096]);
    batch.check().unwrap();
    eprintln!(
        "fixed normal bulk StreamLoop statuses {statuses:?}, exact shared stdin offsets {offsets:?}, empty stdout/stderr"
    );
}
