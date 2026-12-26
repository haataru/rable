//! Finite physical regression on the same held, decoded-checked image.
//! No user path, general file admission, or public artifact. Host evidence
//! is ordinary exit codes and unchanged fixture contents/descriptors only;
//! the complete read/owner trace remains independent modeled evidence.
use super::super::{PreparedFixture, prepare_fixture};
use super::{check_maximum_model_gate, compare, policy, source_plan};
use rable_semantics::{FileOpenPolicy, FileValidatorPolicy, FileValidatorRead, OpenFailure};
use std::{
    fs,
    io::{Read, Seek, Write},
    path::Path,
    process::Command,
    time::{Duration, Instant},
};

const N: usize = 4096;
const PER_CHILD: Duration = Duration::from_secs(5);
const TOTAL: Duration = Duration::from_secs(20);
const INPUT_SENTINEL: &[u8] = b"unused private file validator stdin";
const CASE_COUNT: usize = 10;

struct Case {
    name: &'static str,
    content: Option<Vec<u8>>,
    expected: u8,
}

fn cases() -> [Case; CASE_COUNT] {
    [
        Case {
            name: "missing",
            content: None,
            expected: 3,
        },
        Case {
            name: "empty",
            content: Some(vec![]),
            expected: 0,
        },
        Case {
            name: "plain ASCII",
            content: Some(b"hello\nworld\n".to_vec()),
            expected: 0,
        },
        Case {
            name: "valid multibyte and embedded NUL",
            content: Some(b"a\0\xc2\xa2\xf0\x9f\x98\x80".to_vec()),
            expected: 0,
        },
        Case {
            name: "invalid surrogate",
            content: Some(b"\xed\xa0\x80".to_vec()),
            expected: 1,
        },
        Case {
            name: "truncated scalar",
            content: Some(b"text\xe2\x82".to_vec()),
            expected: 1,
        },
        Case {
            name: "exact cap valid",
            content: Some(vec![b'x'; N]),
            expected: 0,
        },
        Case {
            name: "exact cap invalid",
            content: Some(vec![0xff; N]),
            expected: 1,
        },
        Case {
            name: "one byte over cap valid",
            content: Some(vec![b'x'; N + 1]),
            expected: 4,
        },
        Case {
            name: "one byte over cap malformed",
            content: Some(vec![0xff; N + 1]),
            expected: 4,
        },
    ]
}

struct NativeReady<'a, 'p> {
    fixture: &'a PreparedFixture<'p>,
    cases: [Case; CASE_COUNT],
}

impl<'a, 'p> NativeReady<'a, 'p> {
    fn new(fixture: &'a PreparedFixture<'p>) -> Result<Self, String> {
        fixture.check_bytes()?;
        let plan = fixture.proof.plan();
        if plan.limit != N as u64 || plan.path != b"input.txt" {
            return Err(
                "physical private file regression requires exact fixed validator plan".into(),
            );
        }
        // Repeat every modeled gate row for this exact linked 4096-cap image.
        // An assertion failure or model error cannot construct the marker.
        check_maximum_model_gate(plan, fixture);
        // Also check each literal physical fixture's content using a complete
        // abstract read partition and the independent source reference before
        // any host execution. A regular host file may in practice use different
        // valid short reads; we claim its observed terminal result only.
        let cases = cases();
        for case in &cases {
            let mut reads = Vec::new();
            let open = if let Some(bytes) = &case.content {
                if bytes.len() > N + 1 {
                    return Err("physical fixture content outside bound".into());
                }
                let (main, suffix) = bytes.split_at(bytes.len().min(N));
                if !main.is_empty() {
                    reads.push(FileValidatorRead::Data(main));
                }
                if suffix.is_empty() {
                    reads.push(FileValidatorRead::Eof);
                } else {
                    reads.push(FileValidatorRead::Data(suffix));
                }
                FileOpenPolicy::Opened
            } else {
                FileOpenPolicy::Deny(OpenFailure::ProbeOpen)
            };
            let p = FileValidatorPolicy {
                open,
                ..policy(N as u64, &reads)
            };
            let observed = fixture.observe(p)?;
            compare(plan, p, &observed, case.expected);
        }
        fixture.check_bytes()?;
        Ok(Self { fixture, cases })
    }

    fn run(self) -> Result<(), String> {
        let deadline = Instant::now() + TOTAL;
        for case in &self.cases {
            self.fixture.check_bytes()?;
            let result = run_original(&self, case, deadline);
            self.fixture.check_bytes()?;
            let actual = result?;
            if actual != case.expected {
                return Err(format!(
                    "physical fixed-file case {} returned {actual}, expected {}",
                    case.name, case.expected
                ));
            }
        }
        Ok(())
    }
}

fn regular_length(path: &Path) -> Option<u64> {
    let meta = fs::symlink_metadata(path).ok()?;
    meta.is_file().then_some(meta.len())
}

fn absent(path: &Path) -> bool {
    fs::symlink_metadata(path).is_err_and(|e| e.kind() == std::io::ErrorKind::NotFound)
}

fn content_matches(path: &Path, content: Option<&[u8]>) -> Result<bool, String> {
    let Some(content) = content else {
        return Ok(absent(path));
    };
    if content.len() > N + 1 || regular_length(path) != Some(content.len() as u64) {
        return Ok(false);
    }
    let file = fs::File::open(path).map_err(|e| e.to_string())?;
    let mut actual = vec![];
    file.take((N + 2) as u64)
        .read_to_end(&mut actual)
        .map_err(|e| e.to_string())?;
    Ok(actual == content && regular_length(path) == Some(content.len() as u64))
}

fn create_new(path: &Path, bytes: &[u8]) -> Result<(), String> {
    let mut file = fs::OpenOptions::new()
        .create_new(true)
        .write(true)
        .open(path)
        .map_err(|e| e.to_string())?;
    file.write_all(bytes).map_err(|e| e.to_string())
}

// Sole physical target: the original, retained, exact checked executable in
// its private temp directory. Each case sees only a new test-owned `input.txt`
// or its intentional absence. No shell, inherited path, arbitrary executable,
// user-provided data, or system-wide change. prlimit disables child core dumps.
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
    if let Some(content) = &case.content {
        create_new(&file_path, content)?;
    }
    create_new(&stdin_path, INPUT_SENTINEL)?;
    create_new(&stdout_path, &[])?;
    create_new(&stderr_path, &[])?;
    if !content_matches(&file_path, case.content.as_deref())? {
        return Err("physical fixture content not stable before launch".into());
    }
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
        .current_dir(directory.path())
        .stdin(stdin.try_clone().map_err(|e| e.to_string())?)
        .stdout(stdout)
        .stderr(stderr);
    let deadline = (Instant::now() + PER_CHILD).min(total_deadline);
    if Instant::now() >= deadline {
        return Err("private file validator timeout before launch".into());
    }
    let mut child = cmd.spawn().map_err(|e| e.to_string())?;
    let status = loop {
        let bounded = regular_length(&stdout_path) == Some(0)
            && regular_length(&stderr_path) == Some(0)
            && regular_length(&stdin_path) == Some(INPUT_SENTINEL.len() as u64)
            && match &case.content {
                Some(content) => regular_length(&file_path) == Some(content.len() as u64),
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
                return Err("physical file validator failed or exceeded time/output bounds".into());
            }
        }
    };
    if regular_length(&stdout_path) != Some(0)
        || regular_length(&stderr_path) != Some(0)
        || stdin.stream_position().map_err(|e| e.to_string())? != 0
        || !content_matches(&stdin_path, Some(INPUT_SENTINEL))?
        || !content_matches(&file_path, case.content.as_deref())?
        || Instant::now() >= deadline
    {
        return Err(
            "physical file validator changed fixture/descriptors or exceeded deadline".into(),
        );
    }
    status
        .code()
        .and_then(|code| u8::try_from(code).ok())
        .ok_or_else(|| format!("physical file validator did not exit normally: {status:?}"))
}

#[test]
fn private_closed_file_validator_physical_runs_only_after_exact_model_gate() {
    let plan = source_plan(N as u64);
    let proof = rable_logic::verify_file_validator(&plan).unwrap();
    let fixture = prepare_fixture(&proof).unwrap();
    NativeReady::new(&fixture).unwrap().run().unwrap();
}

#[test]
fn private_file_validator_physical_marker_refuses_changed_original() {
    let plan = source_plan(N as u64);
    let proof = rable_logic::verify_file_validator(&plan).unwrap();
    let fixture = prepare_fixture(&proof).unwrap();
    fs::OpenOptions::new()
        .append(true)
        .open(&fixture.path)
        .unwrap()
        .write_all(&[0])
        .unwrap();
    assert!(NativeReady::new(&fixture).is_err());
}
