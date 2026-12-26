//! Separate controlled physical regression for three exact benign typed
//! graphs. Never converts the generic model-only image into an executable.
//! Physical outcomes are just normal exits and empty untouched stdio, not
//! a claim of host allocation histories or machine trace equivalence.
use super::super::{
    LinkedImage, check_image, graph_compare, graph_frame, link_image, object_model,
    required_primitives,
};
use super::{
    A, ByteSequenceCompletion, FUEL, ModuleCompletion, NOMINALS, P, R, SCALARS,
    TypedGraphFixtureFrame, TypedGraphFixtureObservation, Value, ZERO_ONLY, descriptor_roles_match,
    evaluate_byte_sequence_graph, expected_nominals, expected_scalars, ir, lower,
    lower_byte_sequence_graph, model_closed_typed_graph_elf, prepare_native_sequence_layout,
    prepare_typed_machine_layout, response, run_module, verify_sequence_module,
};
use rable_logic::{PreparedTypedMachineLayout, SequenceByteError};
use rable_semantics::owned_sequence_reference::Incomplete;
use std::{
    collections::BTreeSet,
    fs,
    io::Seek,
    os::unix::fs::PermissionsExt,
    path::{Path, PathBuf},
    process::Command,
    time::{Duration, Instant},
};

const INPUT: &[u8] = b"unused private typed graph fixture input";
const CHILD_LIMIT: Duration = Duration::from_secs(5);

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ExactFixture {
    Scalars,
    Nominals,
    Zero,
}

impl ExactFixture {
    fn source(self) -> &'static str {
        match self {
            Self::Scalars => SCALARS,
            Self::Nominals => NOMINALS,
            Self::Zero => ZERO_ONLY,
        }
    }

    fn max_growth(self) -> usize {
        match self {
            Self::Scalars => 2,
            Self::Nominals => 3,
            Self::Zero => 0,
        }
    }

    fn normal(self) -> u8 {
        match self {
            Self::Scalars => 173,
            Self::Nominals => 231,
            Self::Zero => 83,
        }
    }

    // Only the already-independent literal fixture expectations, including
    // raw retired payloads. Incomplete inputs never reach an indexing oracle.
    fn literal(self, schedule: &[A]) -> Result<(u8, usize, Vec<Vec<u8>>), String> {
        if schedule.len() > self.max_growth() {
            return Err("literal typed graph history exceeds bound".into());
        }
        let choices: Vec<_> = schedule.iter().copied().map(response).collect();
        match self {
            Self::Zero => Ok((83, 0, vec![vec![]])),
            Self::Scalars if choices.first() == Some(&R::Denied) || choices.len() == 2 => {
                Ok(expected_scalars(&choices))
            }
            Self::Nominals
                if choices.first() == Some(&R::Denied)
                    || choices.get(1) == Some(&R::Denied)
                    || choices.len() == 3 =>
            {
                Ok(expected_nominals(&choices))
            }
            _ => Err("literal typed graph history is incomplete".into()),
        }
    }
}

// This is a new image from the exact sealed source, not a way to give
// execute permission to PreparedTypedModelFixture. Its only consumer is
// the private NativeReady gate below.
struct RetainedGraph<'p, 'g> {
    kind: ExactFixture,
    plan: &'p PreparedTypedMachineLayout<'g>,
    bytes: Vec<u8>,
    frame: TypedGraphFixtureFrame,
    directory: tempfile::TempDir,
    path: PathBuf,
}

impl<'p, 'g> RetainedGraph<'p, 'g> {
    fn new(kind: ExactFixture, plan: &'p PreparedTypedMachineLayout<'g>) -> Result<Self, String> {
        let module = plan.graph().prepared().verified_module().module();
        if *module != lower(kind.source())
            || plan.capacity_limit() != 64
            || plan.max_growth_responses() != kind.max_growth()
        {
            return Err("physical typed graph must be the exact sealed fixture".into());
        }
        let required = required_primitives(plan)?;
        let (object, captured) =
            object_model(plan, "rable-private-typed-graph-regression", &required)?;
        let LinkedImage {
            bytes,
            frame,
            directory,
            path,
        } = link_image(&object, captured, "private-typed-graph-regression")?;
        let frame = graph_frame(plan, frame)?;
        // New private executable only, read+execute by its owner. No change
        // to the separate 0400 generic model-only image or its constructor.
        fs::set_permissions(&path, fs::Permissions::from_mode(0o500)).map_err(|e| e.to_string())?;
        let result = Self {
            kind,
            plan,
            bytes,
            frame,
            directory,
            path,
        };
        result.check_bytes()?;
        if !descriptor_roles_match(plan, &result.frame) {
            return Err("physical typed graph descriptor differs from exact source layout".into());
        }
        Ok(result)
    }

    fn check_bytes(&self) -> Result<(), String> {
        check_image(&self.path, &self.directory, &self.bytes)?;
        let mode = fs::symlink_metadata(&self.path)
            .map_err(|e| e.to_string())?
            .permissions()
            .mode();
        if mode & 0o7777 != 0o500 {
            return Err("physical typed graph permission differs".into());
        }
        Ok(())
    }

    fn observe(&self, schedule: &[A]) -> Result<TypedGraphFixtureObservation, String> {
        self.check_bytes()?;
        if schedule.len() > self.kind.max_growth() {
            return Err("physical typed graph observation outside sealed bound".into());
        }
        let result = model_closed_typed_graph_elf(&self.bytes, FUEL, &self.frame, schedule);
        self.check_bytes()?;
        result
    }

    fn literal_observe(&self, schedule: &[A]) -> Result<TypedGraphFixtureObservation, String> {
        let (status, consumed, dropped) = self.kind.literal(schedule)?;
        let actual = self.observe(schedule)?;
        let mut retired = Vec::new();
        let mut payloads = Vec::new();
        for event in actual
            .events
            .iter()
            .filter(|e| e.site.operation == P::Release)
        {
            let buffer = event
                .before
                .iter()
                .find(|h| h.id == event.owner_id)
                .ok_or("physical typed graph release lacks actual prefix")?;
            retired.push(event.owner_id);
            payloads.push(buffer.bytes.clone());
        }
        if actual.elf.exit_arg != u64::from(status)
            || actual.elf.exit != status
            || actual.allocations_consumed != consumed
            || actual.unused_allocations != schedule.len() - consumed
            || actual.retired != retired
            || payloads != dropped
        {
            return Err(
                "physical typed graph decoded observation differs from literal oracle".into(),
            );
        }
        Ok(actual)
    }

    fn negative_schedules(&self, marker: rable_semantics::TypedSampleMarker) -> Result<(), String> {
        let count = self.kind.max_growth();
        let available = vec![A::Available; count];
        let graph = self.plan.graph();
        let module = graph.prepared().verified_module().module();
        for missing in 0..count {
            let schedule = &available[..missing];
            let logical: Vec<_> = schedule.iter().copied().map(response).collect();
            let source = run_module(module, &logical, ir::MAX_WORK as u64).map_err(|why| {
                format!("physical typed graph incomplete source rejection: {why:?}")
            })?;
            let packed = evaluate_byte_sequence_graph(graph, &logical);
            if source.completion != ModuleCompletion::Incomplete(Incomplete::MissingReserveResponse)
                || source.reserves_consumed != missing
                || !matches!(
                    packed.completion,
                    ByteSequenceCompletion::Stopped {
                        error: SequenceByteError::MissingResponse,
                        ..
                    }
                )
                || packed.responses_consumed != missing
            {
                return Err("physical typed graph incomplete logical schedules differ".into());
            }
            // The reusable comparator itself must reject an incomplete
            // reference before consulting any caller-supplied model result.
            let mut observed = false;
            let rejected = graph_compare::compare_case(self.plan, &self.frame, schedule, |_| {
                observed = true;
                Err("unexpected incomplete decoded callback".into())
            });
            if observed || rejected.is_ok() {
                return Err(
                    "physical typed graph incomplete comparator accepted observation".into(),
                );
            }
            let error = self
                .observe(schedule)
                .err()
                .ok_or("missing typed graph response accepted")?;
            if !error.contains("allocation schedule exhausted") {
                return Err(format!(
                    "physical typed graph unexpected exhaustion error: {error}"
                ));
            }
        }
        let excess = vec![A::Available; count + 1];
        let error = self
            .observe(&excess)
            .err()
            .ok_or("excess typed graph schedule accepted")?;
        if !error.contains("outside sealed bound") {
            return Err(format!(
                "physical typed graph unexpected excess schedule error: {error}"
            ));
        }
        self.check_bytes()?;
        let excess = model_closed_typed_graph_elf(&self.bytes, FUEL, &self.frame, &excess);
        self.check_bytes()?;
        if !excess
            .err()
            .is_some_and(|e| e.contains("exceeds fixed budget"))
        {
            return Err("physical typed graph decoder accepted excess schedule".into());
        }

        // Same exact retained bytes, altered metadata only. The physical
        // process never sees any modified image or caller-selected path.
        let mut changed = self.frame.clone();
        changed
            .markers
            .iter_mut()
            .find(|m| **m == marker)
            .ok_or("physical typed graph missing actual marker descriptor")?
            .value = u64::MAX;
        self.check_bytes()?;
        let bad = model_closed_typed_graph_elf(&self.bytes, FUEL, &changed, &available);
        self.check_bytes()?;
        if !bad
            .err()
            .is_some_and(|e| e.contains("marker value/identity mismatch"))
        {
            return Err("physical typed graph altered actual marker was not rejected".into());
        }
        if self.kind == ExactFixture::Nominals {
            let mut malformed = self.frame.clone();
            let shape = malformed
                .shapes
                .iter_mut()
                .find(|s| !s.bool_lanes.is_empty())
                .ok_or("physical nominal typed graph has no Boolean shape")?;
            shape.bool_lanes.push(shape.width);
            self.check_bytes()?;
            let rejected = model_closed_typed_graph_elf(&self.bytes, FUEL, &malformed, &available);
            self.check_bytes()?;
            if !rejected
                .err()
                .is_some_and(|e| e.contains("Boolean lane catalog differs"))
            {
                return Err(
                    "physical typed graph altered Boolean metadata was not rejected".into(),
                );
            }
        }
        if self.kind == ExactFixture::Zero
            && self.frame.calls.iter().any(|s| s.operation == P::Grow)
        {
            return Err("physical zero-only typed graph introduced a growth call".into());
        }
        Ok(())
    }
}

struct NativeReady<'a, 'p, 'g> {
    fixture: &'a RetainedGraph<'p, 'g>,
}

impl<'a, 'p, 'g> NativeReady<'a, 'p, 'g> {
    fn new(fixture: &'a RetainedGraph<'p, 'g>) -> Result<Self, String> {
        fixture.check_bytes()?;
        // Obtain the gate solely by the independent fallible source, packed
        // byte and actual decoded comparison on this exact retained image.
        let mut normal_marker = None;
        let facts = graph_compare::compare_all(fixture.plan, &fixture.frame, |schedule| {
            let actual = fixture.literal_observe(schedule)?;
            if schedule.iter().all(|&a| a == A::Available) {
                normal_marker = Some(
                    actual
                        .boundaries
                        .first()
                        .ok_or("missing complete typed graph marker")?
                        .site,
                );
            }
            Ok(actual)
        })?;
        let count = fixture.kind.max_growth();
        if facts.len() != (1usize << count) {
            return Err("physical typed graph did not compare every complete history".into());
        }
        let mut histories = BTreeSet::new();
        for fact in facts {
            if fact.schedule.len() != count {
                return Err("physical typed graph compared noncomplete history".into());
            }
            let mask = fact
                .schedule
                .iter()
                .fold(0u8, |mask, &a| mask * 2 + u8::from(a == A::Available));
            let (literal, consumed, _) = fixture.kind.literal(&fact.schedule)?;
            if !histories.insert(mask) || fact.status != literal || fact.consumed != consumed {
                return Err(
                    "physical typed graph complete history facts differ from literal".into(),
                );
            }
            if mask == (1u8 << count) - 1 && literal != fixture.kind.normal() {
                return Err("physical typed graph all-available literal differs".into());
            }
        }
        if histories.len() != (1usize << count) {
            return Err("physical typed graph complete response coverage differs".into());
        }
        // Also compare the genuinely completed short histories; no fake
        // response is required after an early allocation denial.
        let shorts: &[&[A]] = match fixture.kind {
            ExactFixture::Scalars => &[&[A::Denied]],
            ExactFixture::Nominals => &[&[A::Denied], &[A::Available, A::Denied]],
            ExactFixture::Zero => &[],
        };
        for schedule in shorts {
            let fact = graph_compare::compare_case(fixture.plan, &fixture.frame, schedule, |s| {
                fixture.literal_observe(s)
            })?;
            let (literal, consumed, _) = fixture.kind.literal(schedule)?;
            if fact.schedule != *schedule || fact.status != literal || fact.consumed != consumed {
                return Err("physical typed graph completed short history differs".into());
            }
        }
        fixture.negative_schedules(normal_marker.ok_or("missing normal typed graph marker")?)?;
        fixture.check_bytes()?;
        Ok(Self { fixture })
    }

    fn run(self) -> Result<u8, String> {
        self.fixture.check_bytes()?;
        let result = run_original(&self);
        self.fixture.check_bytes()?;
        let actual = result?;
        if actual != self.fixture.kind.normal() {
            return Err(format!(
                "physical typed graph normal result {actual}, expected {}",
                self.fixture.kind.normal()
            ));
        }
        Ok(actual)
    }
}

fn file_length(path: &Path) -> Option<u64> {
    let info = fs::symlink_metadata(path).ok()?;
    info.is_file().then_some(info.len())
}

// Sole physical command path for the exact typed graph regressions.
// It cannot be called with a model-only image, external path, dynamic
// command, user data or supplied success status. This is not a host sandbox.
fn run_original(gate: &NativeReady<'_, '_, '_>) -> Result<u8, String> {
    let fixture = gate.fixture;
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
    let deadline = Instant::now() + CHILD_LIMIT;
    let mut child = Command::new("/usr/bin/prlimit")
        .args(["--core=0:0", "--"])
        .arg(&fixture.path)
        .env_clear()
        .env("PATH", "")
        .current_dir(directory.path())
        .stdin(input.try_clone().map_err(|e| e.to_string())?)
        .stdout(stdout)
        .stderr(stderr)
        .spawn()
        .map_err(|e| e.to_string())?;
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
                return Err("physical typed graph failed or exceeded time/output bounds".into());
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
        return Err("physical typed graph descriptor observation or deadline differs".into());
    }
    status
        .code()
        .and_then(|code| u8::try_from(code).ok())
        .ok_or_else(|| format!("physical typed graph did not return normally: {status:?}"))
}

fn run_fixture(kind: ExactFixture) {
    let module = lower(kind.source());
    let proof = verify_sequence_module(&module).unwrap();
    let typed = prepare_native_sequence_layout(&proof).unwrap();
    let graph = lower_byte_sequence_graph(&typed).unwrap();
    let plan = prepare_typed_machine_layout(&graph).unwrap();
    let fixture = RetainedGraph::new(kind, &plan).unwrap();
    let ready = NativeReady::new(&fixture).unwrap();
    assert_eq!(ready.run().unwrap(), kind.normal());
}

#[test]
fn private_generic_typed_scalars_run_only_after_complete_same_image_model_gate() {
    run_fixture(ExactFixture::Scalars);
}

#[test]
fn private_generic_typed_nominals_run_only_after_complete_same_image_model_gate() {
    run_fixture(ExactFixture::Nominals);
}

#[test]
fn private_generic_typed_zero_runs_only_after_complete_same_image_model_gate() {
    run_fixture(ExactFixture::Zero);
}

#[test]
fn private_generic_typed_gate_rejects_changed_original_image() {
    use std::io::Write;
    let module = lower(SCALARS);
    let proof = verify_sequence_module(&module).unwrap();
    let typed = prepare_native_sequence_layout(&proof).unwrap();
    let graph = lower_byte_sequence_graph(&typed).unwrap();
    let plan = prepare_typed_machine_layout(&graph).unwrap();
    let fixture = RetainedGraph::new(ExactFixture::Scalars, &plan).unwrap();
    // Test-owned image tamper only; restoring mode cannot restore identity.
    fs::set_permissions(&fixture.path, fs::Permissions::from_mode(0o600)).unwrap();
    fs::OpenOptions::new()
        .append(true)
        .open(&fixture.path)
        .unwrap()
        .write_all(&[0])
        .unwrap();
    fs::set_permissions(&fixture.path, fs::Permissions::from_mode(0o500)).unwrap();
    assert!(NativeReady::new(&fixture).is_err());
}
