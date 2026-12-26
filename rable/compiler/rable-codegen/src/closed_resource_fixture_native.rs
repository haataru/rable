//! Controlled native regression for the exact closed resource journal.
//! No public artifact/admission or external input/program selection. The
//! private marker is constructed only after full literal/source/model
//! comparison on the same original retained linked image.
use super::super::{PreparedFixture, prepare_fixture};
use super::{
    Allocation, Completion, Value, compare, journal, oracle, prepare_closed_resource_plan,
    reference, reference_schedule, verify_resource_program,
};
use std::{
    collections::BTreeSet,
    fs,
    io::Seek,
    path::Path,
    process::Command,
    time::{Duration, Instant},
};

const PER_CHILD: Duration = Duration::from_secs(5);
const TOTAL: Duration = Duration::from_secs(15);
const INPUT: &[u8] = b"unused resource fixture input";
const MAX_LIMIT: u64 = 1024 * 1024;
const MIN_LIMIT: u64 = 128 * 1024;
const STEP: usize = 4096;
const MAX_TRIALS: usize = 225;

// Physical observations are only process status, byte/cursor observations
// and the imposed address-space limit. The complete owner/role/identity,
// allocation, write and cleanup trace remains independent modeled evidence.
#[derive(Debug)]
struct PhysicalObservation {
    success: u8,
    denial: u8,
    denial_limit: u64,
    trials: usize,
    observed_codes: BTreeSet<u8>,
}

struct NativeReady<'a, 'p, 'proof> {
    fixture: &'a PreparedFixture<'p, 'proof>,
    codes: [u8; 8],
}

impl<'a, 'p, 'proof> NativeReady<'a, 'p, 'proof> {
    fn new(fixture: &'a PreparedFixture<'p, 'proof>) -> Result<Self, String> {
        fixture.check_bytes()?;
        let program = journal();
        // Independent literal traces must match actual source semantics
        // before any model result is used. The existing complete comparator
        // checks every event, not merely the terminal code.
        oracle::assert_traces(&program);
        let mut codes = [0; 8];
        use Allocation::{Available as A, Denied as D};
        for (index, code) in codes.iter_mut().enumerate() {
            let schedule = [4, 2, 1].map(|bit| if index & bit == 0 { D } else { A });
            let expected = reference::run(&program, &reference_schedule(&schedule), 65_536)
                .map_err(|why| format!("physical gate source reference: {why:?}"))?;
            let Completion::Returned(Value::U8(source_code)) = expected.completion else {
                return Err("literal journal source did not return a byte code".into());
            };
            let actual = fixture.observe(&schedule)?;
            compare(&program, &schedule, &actual);
            *code = source_code;
        }
        // Literal outcomes belong to the independently checked fixed
        // journal; no machine-derived code is an expected native result.
        if codes != [20, 20, 20, 20, 21, 21, 22, 42] {
            return Err("physical journal literal code coverage incomplete".into());
        }
        let short = fixture.observe(&[D])?;
        compare(&program, &[D], &short);
        for schedule in [&[][..], &[A][..], &[A, A][..]] {
            let expected = reference::run(&program, &reference_schedule(schedule), 65_536)
                .map_err(|why| format!("physical gate incomplete reference: {why:?}"))?;
            if expected.completion
                != Completion::Incomplete(reference::Incomplete::MissingReserveResponse)
                || fixture.observe(schedule).is_ok()
            {
                return Err("incomplete allocation schedule accepted".into());
            }
        }
        if fixture.observe(&[A, A, A, A]).is_ok() {
            return Err("allocation schedule exceeds private fixture bounds".into());
        }
        fixture.check_bytes()?;
        Ok(Self { fixture, codes })
    }

    fn run_checked(&self, limit: Option<u64>, total_deadline: Instant) -> Result<u8, String> {
        self.fixture.check_bytes()?;
        let result = run_original(self, limit, total_deadline);
        // Verify the exact original path and bytes even on child failure.
        self.fixture.check_bytes()?;
        result
    }

    fn run(self) -> Result<PhysicalObservation, String> {
        let deadline = Instant::now() + TOTAL;
        let success = self.run_checked(None, deadline)?;
        if success != self.codes[7] {
            return Err(format!(
                "ordinary native journal returned {success}, expected 42"
            ));
        }
        let mut observed_codes = BTreeSet::from([success]);
        for (trial, limit) in (MIN_LIMIT..=MAX_LIMIT).rev().step_by(STEP).enumerate() {
            if trial >= MAX_TRIALS || Instant::now() >= deadline {
                return Err("physical journal denial sweep exceeded its bound".into());
            }
            let code = self.run_checked(Some(limit), deadline)?;
            if !self.codes.contains(&code) {
                return Err(format!(
                    "unexpected physical journal result {code} at {limit}"
                ));
            }
            observed_codes.insert(code);
            // Do not impose model-only allocation decisions on the host.
            // Intermediate denial outcomes 21/22 are recorded only if a real
            // process actually exits with those validated source codes.
            if code == self.codes[0] {
                self.fixture.check_bytes()?;
                return Ok(PhysicalObservation {
                    success,
                    denial: code,
                    denial_limit: limit,
                    trials: trial + 1,
                    observed_codes,
                });
            }
        }
        Err("no ordinary first-positive allocation denial observed".into())
    }
}

fn file_length(path: &Path) -> Option<u64> {
    let info = fs::symlink_metadata(path).ok()?;
    info.is_file().then_some(info.len())
}

// Sole host-process launch in the closed fixture. The command target
// always comes from the marker's retained image, with fixed test-owned
// descriptors and the existing Linux prlimit utility. Limits apply only
// to the child; no system-wide limit or additional runtime capability.
// Observable size polling and deadlines are regression guards, not an
// adversarial sandbox or a claim of actual memory/role trace equivalence.
fn run_original(
    gate: &NativeReady<'_, '_, '_>,
    limit: Option<u64>,
    total_deadline: Instant,
) -> Result<u8, String> {
    let fixture = gate.fixture;
    if limit
        .is_some_and(|n| !(MIN_LIMIT..=MAX_LIMIT).contains(&n) || !n.is_multiple_of(STEP as u64))
    {
        return Err("physical journal address-space limit outside fixed sweep".into());
    }
    let directory = tempfile::tempdir_in(fixture.directory.path()).map_err(|e| e.to_string())?;
    let input_path = directory.path().join("stdin");
    let stdout_path = directory.path().join("stdout");
    let stderr_path = directory.path().join("stderr");
    fs::write(&input_path, INPUT).map_err(|e| e.to_string())?;
    fs::write(&stdout_path, []).map_err(|e| e.to_string())?;
    fs::write(&stderr_path, []).map_err(|e| e.to_string())?;
    let mut input = fs::File::open(&input_path).map_err(|e| e.to_string())?;
    let stdout = fs::OpenOptions::new()
        .write(true)
        .open(&stdout_path)
        .map_err(|e| e.to_string())?;
    let stderr = fs::OpenOptions::new()
        .write(true)
        .open(&stderr_path)
        .map_err(|e| e.to_string())?;

    // Absolute fixed utility path; no shell, arbitrary arguments, caller
    // input or replacement executable. Ordinary run has no AS limit.
    // Disable child core dumps even on an unexpected abnormal exit.
    let mut command = Command::new("/usr/bin/prlimit");
    if let Some(limit) = limit {
        command.arg(format!("--as={limit}:{limit}"));
    }
    command
        .args(["--core=0:0", "--"])
        .arg(&fixture.path)
        .env_clear()
        .env("PATH", "")
        .current_dir(directory.path())
        .stdin(input.try_clone().map_err(|e| e.to_string())?)
        .stdout(stdout)
        .stderr(stderr);
    let deadline = (Instant::now() + PER_CHILD).min(total_deadline);
    if Instant::now() >= deadline {
        return Err("physical journal deadline exhausted before child".into());
    }
    let mut child = command.spawn().map_err(|e| e.to_string())?;
    let status = loop {
        let bounded = file_length(&stdout_path) == Some(0)
            && file_length(&stderr_path) == Some(0)
            && file_length(&input_path) == Some(INPUT.len() as u64);
        match child.try_wait() {
            Ok(Some(status)) if bounded && Instant::now() < deadline => break status,
            Ok(None) if bounded && Instant::now() < deadline => {
                std::thread::sleep(Duration::from_millis(1));
            }
            _ => {
                let _ = child.kill();
                let _ = child.wait();
                return Err("physical journal failed or exceeded time/output bounds".into());
            }
        }
    };
    if file_length(&stdout_path) != Some(0)
        || file_length(&stderr_path) != Some(0)
        || file_length(&input_path) != Some(INPUT.len() as u64)
        || input.stream_position().map_err(|e| e.to_string())? != 0
        || fs::read(&input_path).map_err(|e| e.to_string())? != INPUT
        || Instant::now() >= deadline
    {
        return Err("physical journal descriptor observation mismatch or deadline exceeded".into());
    }
    // A signal, startup failure, or utility diagnostic is not a successful
    // language-level allocation denial. Only an ordinary source code can
    // be accepted by the marker's independently checked mapping.
    status
        .code()
        .and_then(|value| u8::try_from(value).ok())
        .ok_or_else(|| format!("physical journal did not return normally: {status:?}"))
}

#[test]
fn private_resource_journal_runs_only_after_exact_complete_model_gate() {
    let program = journal();
    let proof = verify_resource_program(&program).unwrap();
    let plan = prepare_closed_resource_plan(proof.execution_plan().unwrap()).unwrap();
    let fixture = prepare_fixture(&plan).unwrap();
    let ready = NativeReady::new(&fixture).unwrap();
    let actual = ready.run().unwrap();
    assert_eq!((actual.success, actual.denial), (42, 20));
    assert!((MIN_LIMIT..=MAX_LIMIT).contains(&actual.denial_limit));
    assert!((1..=MAX_TRIALS).contains(&actual.trials));
    assert!(actual.observed_codes.contains(&42) && actual.observed_codes.contains(&20));
    eprintln!(
        "private physical journal: exact success {}, first-positive allocation denial {} at RLIMIT_AS={} after {} trials; actual codes {:?}",
        actual.success, actual.denial, actual.denial_limit, actual.trials, actual.observed_codes
    );
}

#[test]
fn private_resource_native_marker_rejects_changed_original_image() {
    use std::io::Write;
    let program = journal();
    let proof = verify_resource_program(&program).unwrap();
    let plan = prepare_closed_resource_plan(proof.execution_plan().unwrap()).unwrap();
    let fixture = prepare_fixture(&plan).unwrap();
    // Tamper only with this test-owned temporary image; the marker must
    // reject before any decoded or physical observation is accepted.
    fs::OpenOptions::new()
        .append(true)
        .open(&fixture.path)
        .unwrap()
        .write_all(&[0])
        .unwrap();
    assert!(NativeReady::new(&fixture).is_err());
}
