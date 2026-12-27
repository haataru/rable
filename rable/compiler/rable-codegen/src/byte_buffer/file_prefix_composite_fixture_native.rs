//! Finite controlled physical regression on two exact, separately linked
//! FileComposite source fixtures. The model-only image is never converted.
//! Host evidence concerns ordinary exits and untouched scratch contents and
//! descriptors, not actual host read partitions or physical cleanup traces.
use super::super::{FUEL, check, link_fixture, read_image};
use super::{
    Analyzer, Expected, ModelObservation, check_negative_schedules, check_source_rejections,
    check_success_corpus, check_transport_corpus, compare, policy, proof, source,
};
use rable_logic::file_prefix_composite::VerifiedFilePrefixComposite;
use rable_mir::file_prefix_composite::check_file_prefix_composite_source;
use rable_semantics::{
    ElfFilePrefixCompositeObservation, FileOpenPolicy, FilePrefixCompositePolicy,
    FileValidatorRead, OpenFailure, model_closed_file_prefix_composite_elf,
};
use std::{
    fs,
    io::{Read, Seek, Write},
    os::unix::fs::{MetadataExt, PermissionsExt},
    path::{Path, PathBuf},
    process::Command,
    time::{Duration, Instant},
};

const N: usize = 16;
const CASE_COUNT: usize = 10;
const PER_CHILD: Duration = Duration::from_secs(5);
const TOTAL: Duration = Duration::from_secs(20);
const INPUT_SENTINEL: &[u8] = b"unused private file prefix stdin";
const RAW: &[u8] = &[0xff, 0x80, 0];
const FULL: &[u8] = &[
    b'1', 0, 0x80, 0xff, b'X', b'Y', b'Z', 0, b'9', 0xff, 0x80, 0, b'A', b'B', b'C', 10,
];

struct Case {
    name: &'static str,
    content: Option<&'static [u8]>,
    expected: u8,
}
fn cases(analyzer: Analyzer) -> [Case; CASE_COUNT] {
    // Literal statuses are independent of both source and machine model.
    let rows = [
        ("missing", None, [131, 131]),
        ("empty", Some(&b""[..]), [0, 4]),
        ("plain ASCII", Some(&b"hello"[..]), [1, 4]),
        ("leading digit", Some(&b"7"[..]), [2, 4]),
        ("LF first", Some(&b"\nabcdefghi"[..]), [1, 5]),
        ("LF ninth", Some(&b"1ABCDEFG\nxyz"[..]), [2, 6]),
        ("exact16 raw high lanes", Some(FULL), [3, 7]),
        ("exact16 plain", Some(&b"abcdefghijklmnop"[..]), [1, 4]),
        (
            "one over bound",
            Some(&b"0123456789abcdefg"[..]),
            [132, 132],
        ),
        ("non-UTF8 raw bytes", Some(RAW), [1, 4]),
    ];
    let idx = match analyzer {
        Analyzer::Digits => 0,
        Analyzer::Lf => 1,
    };
    rows.map(|(name, content, expected)| Case {
        name,
        content,
        expected: expected[idx],
    })
}

// A fresh exact linked candidate, not any conversion or mode mutation of
// the existing PreparedFixture (which remains strictly nonexecutable).
struct RetainedNative<'p> {
    analyzer: Analyzer,
    proof: &'p VerifiedFilePrefixComposite,
    bytes: Vec<u8>,
    directory: tempfile::TempDir,
    path: PathBuf,
    device: u64,
    inode: u64,
}
impl<'p> RetainedNative<'p> {
    fn new(analyzer: Analyzer, proof: &'p VerifiedFilePrefixComposite) -> Result<Self, String> {
        let exact = source(N as u64, analyzer);
        let ast = rable_syntax::parse(&exact)
            .map_err(|why| format!("exact physical prefix fixture parse: {why:?}"))?;
        let expected = check_file_prefix_composite_source(&ast)
            .map_err(|why| format!("exact physical prefix fixture binding: {why:?}"))?;
        let plan = check(proof)?;
        if proof.source() != &expected || plan.limit != N as u64 || plan.path != *b"input.txt" {
            return Err("physical prefix requires one exact sealed benign fixture".into());
        }
        let directory = tempfile::tempdir().map_err(|e| e.to_string())?;
        let output = directory.path().join("private-physical-file-prefix");
        let bytes = link_fixture(proof, &output)?;
        let path = fs::canonicalize(&output).map_err(|e| e.to_string())?;
        fs::set_permissions(&path, fs::Permissions::from_mode(0o500)).map_err(|e| e.to_string())?;
        let meta = fs::symlink_metadata(&path).map_err(|e| e.to_string())?;
        let fixture = Self {
            analyzer,
            proof,
            bytes,
            directory,
            path,
            device: meta.dev(),
            inode: meta.ino(),
        };
        fixture.check_bytes()?;
        Ok(fixture)
    }
}
impl ModelObservation for RetainedNative<'_> {
    fn proof(&self) -> &VerifiedFilePrefixComposite {
        self.proof
    }
    fn check_bytes(&self) -> Result<(), String> {
        let meta = fs::symlink_metadata(&self.path).map_err(|e| e.to_string())?;
        if !meta.is_file()
            || meta.dev() != self.device
            || meta.ino() != self.inode
            || meta.permissions().mode() & 0o7777 != 0o500
            || fs::canonicalize(&self.path).map_err(|e| e.to_string())? != self.path
            || self.path.parent()
                != Some(
                    fs::canonicalize(self.directory.path())
                        .map_err(|e| e.to_string())?
                        .as_path(),
                )
            || read_image(&self.path)? != self.bytes
        {
            return Err("private physical prefix image changed or escaped its directory".into());
        }
        Ok(())
    }
    fn observe(
        &self,
        p: FilePrefixCompositePolicy<'_>,
    ) -> Result<ElfFilePrefixCompositeObservation, String> {
        let plan = check(self.proof)?;
        if plan.limit != N as u64 || p.max_bytes != plan.limit || p.allocations.len() > 3 {
            return Err("physical prefix model policy outside exact sealed bounds".into());
        }
        self.check_bytes()?;
        let observed = model_closed_file_prefix_composite_elf(&self.bytes, FUEL, p);
        self.check_bytes()?;
        observed
    }
}

// The sole physical launch capability in this test module. Both exact
// candidates must obtain the marker before either is executed. Failed or
// incomplete models, negative controls, and changed image checks cannot
// produce NativeReady: all existing model assertions remain mandatory.
struct NativeReady<'a, 'p> {
    fixture: &'a RetainedNative<'p>,
    cases: [Case; CASE_COUNT],
}
impl<'a, 'p> NativeReady<'a, 'p> {
    fn new(fixture: &'a RetainedNative<'p>) -> Result<Self, String> {
        fixture.check_bytes()?;
        let analyzer = fixture.analyzer;
        let proof = fixture.proof;
        let high = check_success_corpus(proof, fixture, analyzer);
        assert_eq!(
            high,
            match analyzer {
                Analyzer::Digits => 3,
                Analyzer::Lf => 7,
            }
        );
        check_transport_corpus(proof, fixture, analyzer);
        check_negative_schedules(proof, fixture);
        check_source_rejections(&source(N as u64, analyzer), analyzer);
        // Every literal physical input is independently compared with actual
        // sealed-source reference and exact retained machine model, before
        // any native child. A regular host file may use different valid
        // short-read partitions; only its ordinary final result is compared.
        let cases = cases(analyzer);
        for case in &cases {
            use FileValidatorRead::{Data, Eof};
            match case.content {
                None => {
                    assert_eq!(case.expected, 131);
                    let observed = compare(
                        proof,
                        fixture,
                        FilePrefixCompositePolicy {
                            open: FileOpenPolicy::Deny(OpenFailure::ProbeOpen),
                            ..policy(N as u64, &[])
                        },
                        analyzer,
                        Expected::Transport(131),
                    );
                    assert_eq!(observed.file.elf.exit, case.expected);
                }
                Some(bytes) => {
                    if bytes.len() > N + 1 {
                        return Err("physical prefix fixture exceeds bound plus probe".into());
                    }
                    let (main, suffix) = bytes.split_at(bytes.len().min(N));
                    let expected = if suffix.is_empty() {
                        assert_eq!(analyzer.expected(bytes), case.expected);
                        Expected::Application(bytes)
                    } else {
                        assert_eq!(case.expected, 132);
                        Expected::Transport(132)
                    };
                    // Whole returned main and one terminal response, plus
                    // the most fragmented bytewise main progress schedule.
                    for unit in [N, 1] {
                        let mut reads: Vec<_> = main.chunks(unit).map(Data).collect();
                        reads.push(if suffix.is_empty() { Eof } else { Data(suffix) });
                        let observed =
                            compare(proof, fixture, policy(N as u64, &reads), analyzer, expected);
                        assert_eq!(observed.file.elf.exit, case.expected);
                    }
                }
            }
        }
        fixture.check_bytes()?;
        Ok(Self { fixture, cases })
    }
    fn run(self) -> Result<(), String> {
        let deadline = Instant::now() + TOTAL;
        for case in &self.cases {
            self.fixture.check_bytes()?;
            let observed = run_original(&self, case, deadline);
            self.fixture.check_bytes()?;
            let actual = observed?;
            if actual != case.expected {
                return Err(format!(
                    "physical fixed-file prefix {} exit {actual}, expected {}",
                    case.name, case.expected
                ));
            }
        }
        Ok(())
    }
}

fn fingerprint(path: &Path) -> Option<(u64, u64, u64)> {
    let info = fs::symlink_metadata(path).ok()?;
    info.is_file()
        .then_some((info.dev(), info.ino(), info.len()))
}
fn absent(path: &Path) -> bool {
    fs::symlink_metadata(path).is_err_and(|e| e.kind() == std::io::ErrorKind::NotFound)
}
fn content_matches(path: &Path, content: &[u8], expected: (u64, u64, u64)) -> Result<bool, String> {
    if fingerprint(path) != Some(expected) || expected.2 != content.len() as u64 {
        return Ok(false);
    }
    let file = fs::File::open(path).map_err(|e| e.to_string())?;
    let mut bytes = Vec::new();
    file.take(content.len() as u64 + 1)
        .read_to_end(&mut bytes)
        .map_err(|e| e.to_string())?;
    Ok(bytes == content && fingerprint(path) == Some(expected))
}
fn create_new(path: &Path, bytes: &[u8]) -> Result<(u64, u64, u64), String> {
    let mut file = fs::OpenOptions::new()
        .create_new(true)
        .write(true)
        .open(path)
        .map_err(|e| e.to_string())?;
    file.write_all(bytes).map_err(|e| e.to_string())?;
    let meta = file.metadata().map_err(|e| e.to_string())?;
    let expected = (meta.dev(), meta.ino(), meta.len());
    if !meta.is_file() || !content_matches(path, bytes, expected)? {
        return Err("private physical prefix fixture creation differed".into());
    }
    Ok(expected)
}

// Sole native execution path: exact retained checked candidate; fresh
// private test directory, only the predetermined literal input.txt or its
// deliberate absence, no arbitrary selected path/shell/inherited environment.
// Deadlines and child-only core restriction are regression guards, not a
// sandbox or physical trace proof.
fn run_original(
    gate: &NativeReady<'_, '_>,
    case: &Case,
    total_deadline: Instant,
) -> Result<u8, String> {
    let directory =
        tempfile::tempdir_in(gate.fixture.directory.path()).map_err(|e| e.to_string())?;
    let file_path = directory.path().join("input.txt");
    let stdin_path = directory.path().join("stdin");
    let stdout_path = directory.path().join("stdout");
    let stderr_path = directory.path().join("stderr");
    let file_id = case
        .content
        .map(|bytes| create_new(&file_path, bytes))
        .transpose()?;
    if file_id.is_none() && !absent(&file_path) {
        return Err("missing input fixture unexpectedly exists".into());
    }
    let stdin_id = create_new(&stdin_path, INPUT_SENTINEL)?;
    let stdout_id = create_new(&stdout_path, &[])?;
    let stderr_id = create_new(&stderr_path, &[])?;
    let mut stdin = fs::File::open(&stdin_path).map_err(|e| e.to_string())?;
    let stdout = fs::OpenOptions::new()
        .write(true)
        .open(&stdout_path)
        .map_err(|e| e.to_string())?;
    let stderr = fs::OpenOptions::new()
        .write(true)
        .open(&stderr_path)
        .map_err(|e| e.to_string())?;
    let mut cmd = Command::new("/usr/bin/prlimit");
    cmd.args(["--core=0:0", "--"])
        .arg(&gate.fixture.path)
        .env_clear()
        .env("PATH", "")
        .current_dir(directory.path())
        .stdin(stdin.try_clone().map_err(|e| e.to_string())?)
        .stdout(stdout)
        .stderr(stderr);
    let deadline = (Instant::now() + PER_CHILD).min(total_deadline);
    if Instant::now() >= deadline {
        return Err("private physical prefix deadline before launch".into());
    }
    let mut child = cmd.spawn().map_err(|e| e.to_string())?;
    let status = loop {
        let bounded = fingerprint(&stdout_path) == Some(stdout_id)
            && fingerprint(&stderr_path) == Some(stderr_id)
            && fingerprint(&stdin_path) == Some(stdin_id)
            && match file_id {
                Some(id) => fingerprint(&file_path) == Some(id),
                None => absent(&file_path),
            };
        match child.try_wait() {
            Ok(Some(status)) if bounded && Instant::now() < deadline => break status,
            Ok(None) if bounded && Instant::now() < deadline => {
                std::thread::sleep(Duration::from_millis(1))
            }
            _ => {
                let _ = child.kill();
                let _ = child.wait();
                return Err("physical prefix child failed or exceeded time/content bounds".into());
            }
        }
    };
    let stable = match (case.content, file_id) {
        (Some(bytes), Some(id)) => content_matches(&file_path, bytes, id)?,
        (None, None) => absent(&file_path),
        _ => false,
    };
    if !stable
        || !content_matches(&stdin_path, INPUT_SENTINEL, stdin_id)?
        || stdin.stream_position().map_err(|e| e.to_string())? != 0
        || fingerprint(&stdout_path) != Some(stdout_id)
        || fingerprint(&stderr_path) != Some(stderr_id)
        || Instant::now() >= deadline
    {
        return Err("physical prefix changed fixture/descriptors or exceeded deadline".into());
    }
    status
        .code()
        .and_then(|code| u8::try_from(code).ok())
        .ok_or_else(|| format!("physical prefix child did not exit normally: {status:?}"))
}

#[test]
fn private_file_prefix_composite_physical_two_exact_images_after_full_model_gate() {
    let digits = proof(&source(N as u64, Analyzer::Digits));
    let lf = proof(&source(N as u64, Analyzer::Lf));
    let digits = RetainedNative::new(Analyzer::Digits, &digits).unwrap();
    let lf = RetainedNative::new(Analyzer::Lf, &lf).unwrap();
    let digits = NativeReady::new(&digits).unwrap();
    let lf = NativeReady::new(&lf).unwrap();
    // Both held images have completed all checks before the first child.
    digits.run().unwrap();
    lf.run().unwrap();
}

#[test]
fn private_file_prefix_composite_physical_marker_refuses_other_source_and_changed_bytes() {
    let digits = proof(&source(N as u64, Analyzer::Digits));
    assert!(RetainedNative::new(Analyzer::Lf, &digits).is_err());
    let zero = proof(&source(0, Analyzer::Lf));
    assert!(RetainedNative::new(Analyzer::Lf, &zero).is_err());
    let mut fixture = RetainedNative::new(Analyzer::Digits, &digits).unwrap();
    fixture.bytes.push(0);
    assert!(NativeReady::new(&fixture).is_err());
}
