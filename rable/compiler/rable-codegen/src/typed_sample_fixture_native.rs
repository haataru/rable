//! Controlled private physical regression for the exact typed Sample graph.
//! The marker is obtainable only after complete literal/source/byte/decoded
//! comparison of the original retained fixture, not from a path or status
//! supplied by a caller. Physical observations are only process outcomes.
use super::super::{PreparedFixture, prepare_fixture};
use super::{
    A, ByteSequenceCompletion, FUEL, ModuleCompletion, R, SAMPLE, Value, assert_descriptor,
    compare_decoded, evaluate_byte_sequence_graph, ir, lower, lower_byte_sequence_graph,
    model_closed_typed_sample_fixture_elf, prepare_native_sequence_layout,
    prepare_typed_machine_layout, response, run_module, source_steps, verify_sequence_module,
};
use rable_logic::SequenceByteError;
use rable_semantics::owned_sequence_reference::Incomplete;
use std::{
    collections::BTreeSet,
    fs,
    io::Seek,
    path::Path,
    process::Command,
    time::{Duration, Instant},
};

const INPUT: &[u8] = b"unused typed Sample fixture input";
const PER_CHILD: Duration = Duration::from_secs(5);
const TOTAL: Duration = Duration::from_secs(15);
const MIN_LIMIT: u64 = 128 * 1024;
const MAX_LIMIT: u64 = 1024 * 1024;
const STEP: usize = 4096;
const MAX_TRIALS: usize = 225;

#[derive(Debug)]
struct PhysicalObservation {
    success: u8,
    denial: u8,
    denial_limit: u64,
    trials: usize,
    observed_codes: BTreeSet<u8>,
}

struct NativeReady<'a, 'p, 'g> {
    fixture: &'a PreparedFixture<'p, 'g>,
    codes: [u8; 8],
}

impl<'a, 'p, 'g> NativeReady<'a, 'p, 'g> {
    fn new(fixture: &'a PreparedFixture<'p, 'g>) -> Result<Self, String> {
        fixture.check_bytes()?;
        let graph = fixture.plan.graph();
        let module = graph.prepared().verified_module().module();
        if *module != lower(SAMPLE) {
            return Err("physical typed Sample source binding mismatch".into());
        }
        assert_descriptor(fixture.plan, &fixture.frame);
        let mut codes = [0; 8];
        let mut marker = None;
        for (index, code) in codes.iter_mut().enumerate() {
            let schedule = [4, 2, 1].map(|bit| {
                if index & bit == 0 {
                    A::Denied
                } else {
                    A::Available
                }
            });
            let (literal, source_code, observed_marker) = compare_case(fixture, &schedule)?;
            if literal != source_code {
                return Err("physical typed Sample literal source mapping differs".into());
            }
            *code = source_code;
            if index == 7 {
                marker = Some(observed_marker);
            }
        }
        // The peer allocation may fail without ending the journal; growth
        // denial still returns 21. Expected values are independent source
        // outcomes, never the machine's observed exit value.
        if codes != [20, 20, 20, 20, 21, 42, 21, 42] {
            return Err("physical typed Sample literal code coverage incomplete".into());
        }
        let (literal, code, _) = compare_case(fixture, &[A::Denied])?;
        if literal != 20 || code != 20 {
            return Err("short typed Sample allocation mapping differs".into());
        }

        for schedule in [&[][..], &[A::Available][..], &[A::Available, A::Denied][..]] {
            let logical: Vec<_> = schedule.iter().copied().map(response).collect();
            let source = run_module(module, &logical, ir::MAX_WORK as u64)
                .map_err(|why| format!("typed Sample incomplete source: {why:?}"))?;
            let byte = evaluate_byte_sequence_graph(graph, &logical);
            if source.completion != ModuleCompletion::Incomplete(Incomplete::MissingReserveResponse)
                || !matches!(
                    byte.completion,
                    ByteSequenceCompletion::Stopped {
                        error: SequenceByteError::MissingResponse,
                        ..
                    }
                )
                || source.reserves_consumed != logical.len()
                || byte.responses_consumed != logical.len()
            {
                return Err("typed Sample incomplete allocation mapping differs".into());
            }
            let error = fixture
                .observe(schedule)
                .err()
                .ok_or("incomplete typed Sample decoded schedule accepted")?;
            if !error.contains("allocation schedule exhausted") {
                return Err(format!("unexpected typed Sample incomplete error: {error}"));
            }
        }
        let excess = [A::Available; 4];
        let error = fixture
            .observe(&excess)
            .err()
            .ok_or("excess typed Sample schedule accepted")?;
        if !error.contains("outside sealed bound") {
            return Err(format!("unexpected typed Sample excess error: {error}"));
        }
        fixture.check_bytes()?;
        let excess =
            model_closed_typed_sample_fixture_elf(&fixture.bytes, FUEL, &fixture.frame, &excess);
        fixture.check_bytes()?;
        if !excess
            .err()
            .is_some_and(|error| error.contains("exceeds fixed budget"))
        {
            return Err("excess typed Sample decoder schedule accepted".into());
        }

        // The exact same image must reject an inconsistent marker descriptor.
        // No physical execution is performed with the altered descriptor.
        let mut changed = fixture.frame.clone();
        let marker = marker.ok_or("missing actual typed Sample marker")?;
        changed
            .markers
            .iter_mut()
            .find(|m| **m == marker)
            .ok_or("missing bound typed Sample marker")?
            .value = u64::MAX;
        fixture.check_bytes()?;
        let changed = model_closed_typed_sample_fixture_elf(
            &fixture.bytes,
            FUEL,
            &changed,
            &[A::Available; 3],
        );
        fixture.check_bytes()?;
        if !changed
            .err()
            .is_some_and(|error| error.contains("marker value/identity mismatch"))
        {
            return Err("altered typed Sample marker not rejected exactly".into());
        }
        Ok(Self { fixture, codes })
    }

    fn run_checked(&self, limit: Option<u64>, deadline: Instant) -> Result<u8, String> {
        self.fixture.check_bytes()?;
        let result = run_original(self, limit, deadline);
        self.fixture.check_bytes()?;
        result
    }

    fn run(self) -> Result<PhysicalObservation, String> {
        let deadline = Instant::now() + TOTAL;
        let success = self.run_checked(None, deadline)?;
        if success != self.codes[7] {
            return Err(format!(
                "ordinary typed Sample returned {success}, expected 42"
            ));
        }
        let mut observed_codes = BTreeSet::from([success]);
        for (trial, limit) in (MIN_LIMIT..=MAX_LIMIT).rev().step_by(STEP).enumerate() {
            if trial >= MAX_TRIALS || Instant::now() >= deadline {
                return Err("physical typed Sample denial sweep exceeded bound".into());
            }
            let code = self.run_checked(Some(limit), deadline)?;
            if !self.codes.contains(&code) {
                return Err(format!(
                    "unexpected physical typed Sample result {code} at {limit}"
                ));
            }
            observed_codes.insert(code);
            // Host allocator decisions are not imposed or observed as a role
            // trace. Report an intermediate status only if actually returned.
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
        Err("no ordinary first-positive typed Sample allocation denial observed".into())
    }
}

fn compare_case(
    fixture: &PreparedFixture<'_, '_>,
    schedule: &[A],
) -> Result<(u8, u8, rable_semantics::TypedSampleMarker), String> {
    let graph = fixture.plan.graph();
    let module = graph.prepared().verified_module().module();
    let logical: Vec<_> = schedule.iter().copied().map(response).collect();
    let source = run_module(module, &logical, ir::MAX_WORK as u64)
        .map_err(|why| format!("typed Sample source: {why:?}"))?;
    let ModuleCompletion::Returned(Some(Value::U8(status))) = source.completion else {
        return Err("typed Sample source did not complete".into());
    };
    let literal = if logical.first() == Some(&R::Denied) {
        20
    } else if logical.get(2) == Some(&R::Denied) {
        21
    } else if logical.get(2) == Some(&R::Available) {
        42
    } else {
        return Err("typed Sample literal schedule incomplete".into());
    };
    let expected_consumed = if literal == 20 { 1 } else { 3 };
    if status != literal || !source.live.is_empty() || source.reserves_consumed != expected_consumed
    {
        return Err("typed Sample literal source result differs".into());
    }
    let steps = source_steps(module, &source);
    let byte = evaluate_byte_sequence_graph(graph, &logical);
    if byte.completion != ByteSequenceCompletion::Returned(status)
        || byte.steps != steps
        || !byte.live.is_empty()
        || byte.responses_consumed != expected_consumed
        || byte.unused_responses != schedule.len() - expected_consumed
    {
        return Err("typed Sample byte graph differs from literal source".into());
    }
    let actual = fixture.observe(schedule)?;
    if actual.elf.exit_arg != u64::from(status)
        || actual.allocations_consumed != expected_consumed
        || actual.unused_allocations != schedule.len() - expected_consumed
    {
        return Err("typed Sample decoded result differs from literal source".into());
    }
    compare_decoded(module, &steps, &fixture.frame, &actual);
    let marker = actual
        .boundaries
        .first()
        .ok_or("typed Sample missing decoded marker")?
        .site;
    Ok((literal, status, marker))
}

fn file_length(path: &Path) -> Option<u64> {
    let info = fs::symlink_metadata(path).ok()?;
    info.is_file().then_some(info.len())
}

// Sole physical command path for the typed fixture. It accepts only the
// marker's retained image, uses fixed test-owned descriptors and child-only
// limits. This is a bounded regression, not an adversarial host sandbox.
fn run_original(
    gate: &NativeReady<'_, '_, '_>,
    limit: Option<u64>,
    total_deadline: Instant,
) -> Result<u8, String> {
    let fixture = gate.fixture;
    if limit
        .is_some_and(|n| !(MIN_LIMIT..=MAX_LIMIT).contains(&n) || !n.is_multiple_of(STEP as u64))
    {
        return Err("physical typed Sample limit outside sweep".into());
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
        return Err("physical typed Sample deadline before child".into());
    }
    let mut child = command.spawn().map_err(|e| e.to_string())?;
    let status = loop {
        let bounded = file_length(&stdout_path) == Some(0)
            && file_length(&stderr_path) == Some(0)
            && file_length(&input_path) == Some(INPUT.len() as u64);
        match child.try_wait() {
            Ok(Some(status)) if bounded && Instant::now() < deadline => break status,
            Ok(None) if bounded && Instant::now() < deadline => {
                std::thread::sleep(Duration::from_millis(1))
            }
            _ => {
                let _ = child.kill();
                let _ = child.wait();
                return Err("physical typed Sample failed or exceeded time/output bounds".into());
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
        return Err("physical typed Sample descriptor observation mismatch or deadline".into());
    }
    status
        .code()
        .and_then(|code| u8::try_from(code).ok())
        .ok_or_else(|| format!("physical typed Sample did not return normally: {status:?}"))
}

#[test]
fn private_typed_sample_runs_only_after_complete_same_image_model_gate() {
    let module = lower(SAMPLE);
    let proof = verify_sequence_module(&module).unwrap();
    let typed = prepare_native_sequence_layout(&proof).unwrap();
    let graph = lower_byte_sequence_graph(&typed).unwrap();
    let plan = prepare_typed_machine_layout(&graph).unwrap();
    let fixture = prepare_fixture(&plan).unwrap();
    let ready = NativeReady::new(&fixture).unwrap();
    let actual = ready.run().unwrap();
    assert_eq!((actual.success, actual.denial), (42, 20));
    assert!((MIN_LIMIT..=MAX_LIMIT).contains(&actual.denial_limit));
    assert!((1..=MAX_TRIALS).contains(&actual.trials));
    assert!(actual.observed_codes.contains(&42) && actual.observed_codes.contains(&20));
    eprintln!(
        "private physical typed Sample: success {}, first-positive allocation denial {} at RLIMIT_AS={} after {} trials; actual codes {:?}",
        actual.success, actual.denial, actual.denial_limit, actual.trials, actual.observed_codes
    );
}

#[test]
fn private_typed_sample_marker_rejects_changed_original_image() {
    use std::io::Write;
    let module = lower(SAMPLE);
    let proof = verify_sequence_module(&module).unwrap();
    let typed = prepare_native_sequence_layout(&proof).unwrap();
    let graph = lower_byte_sequence_graph(&typed).unwrap();
    let plan = prepare_typed_machine_layout(&graph).unwrap();
    let fixture = prepare_fixture(&plan).unwrap();
    // Test-owned image tamper only; no physical action if byte identity fails.
    fs::OpenOptions::new()
        .append(true)
        .open(&fixture.path)
        .unwrap()
        .write_all(&[0])
        .unwrap();
    assert!(NativeReady::new(&fixture).is_err());
}
