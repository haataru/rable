//! Controlled physical regression for four exact owner-only composed typed
//! fixtures. Every source/byte/decoder comparison runs on the newly linked
//! original before a fixed native child. No model-only image conversion,
//! user path, general export, or claim of physical allocation histories.
use super::super::{CAP, FUEL, check_image, descriptor_from_capture, object, read_image};
use super::*;
use crate::{buffer_link, link_parts};
use std::{
    fs,
    io::Seek,
    os::unix::fs::{MetadataExt, PermissionsExt},
    path::{Path, PathBuf},
    process::Command,
    time::{Duration, Instant},
};

const INPUT: &[u8] = b"unused private composed typed fixture input";
const CHILD_LIMIT: Duration = Duration::from_secs(5);
const NORMAL: u8 = 173;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ExactFixture {
    Take,
    Fresh,
    Repeated,
    Nominal,
}
impl ExactFixture {
    fn source(self) -> String {
        match self {
            Self::Take => TAKE.into(),
            Self::Fresh => FACTORY.into(),
            Self::Repeated => repeated_source(),
            Self::Nominal => distinct_nominal_source(),
        }
    }
    fn growth(self) -> usize {
        if self == Self::Repeated { 3 } else { 2 }
    }
    fn factory(self) -> bool {
        matches!(self, Self::Fresh | Self::Nominal)
    }
    fn repeated(self) -> bool {
        self == Self::Repeated
    }
    fn literal(self, s: &[A]) -> Result<(u8, usize)> {
        if s.len() > self.growth() {
            return Err("physical composed schedule exceeds exact bound".into());
        }
        match s {
            [A::Denied, ..] => Ok((17, 1)),
            [A::Available, A::Available, ..] => Ok((NORMAL, 2)),
            [A::Available, A::Denied, ..] if !self.repeated() => Ok((NORMAL, 2)),
            [A::Available, A::Denied, _] if self.repeated() => Ok((NORMAL, 3)),
            _ => Err("physical composed literal history incomplete".into()),
        }
    }
}

/// Separate original image constructor restricted to exactly known source.
/// No ability to convert the model-only 0400 PreparedFixture to this type.
struct Retained<'p, 'g> {
    kind: ExactFixture,
    plan: &'p PreparedComposedTypedMachineLayout<'g>,
    desc: ComposedTypedFixturePlan,
    bytes: Vec<u8>,
    directory: tempfile::TempDir,
    path: PathBuf,
    device: u64,
    inode: u64,
}
impl<'p, 'g> Retained<'p, 'g> {
    fn new(kind: ExactFixture, plan: &'p PreparedComposedTypedMachineLayout<'g>) -> Result<Self> {
        let source = ir::lower_module(
            &rable_syntax::parse(&kind.source())
                .map_err(|e| format!("exact composed source parse: {e:?}"))?,
        )
        .map_err(|e| format!("exact composed source lower: {e:?}"))?;
        let verified = plan.graph().verified_module();
        if verified.module() != &source
            || plan.capacity_limit() != CAP
            || plan.max_growth_responses() != kind.growth()
            || prepare_native_sequence_layout(verified).is_ok()
        {
            return Err("physical composed gate requires exact verified source and distinct multi-frame profile".into());
        }
        let (object, captured) = object(plan)?;
        let directory = tempfile::tempdir().map_err(|e| e.to_string())?;
        let path = directory.path().join("private-composed-typed-regression");
        let runtime = buffer_link::compile_buffer_runtime(false, false)?;
        link_parts(&object, Some(&runtime), None, &path)?;
        fs::set_permissions(&path, fs::Permissions::from_mode(0o500)).map_err(|e| e.to_string())?;
        let path = fs::canonicalize(path).map_err(|e| e.to_string())?;
        let bytes = read_image(&path)?;
        for c in &captured {
            c.bind(&bytes, plan.entry(), true)?;
        }
        let desc = descriptor_from_capture(plan, captured)?;
        descriptor(plan, &desc)?;
        let meta = fs::symlink_metadata(&path).map_err(|e| e.to_string())?;
        let this = Self {
            kind,
            plan,
            desc,
            bytes,
            directory,
            path,
            device: meta.dev(),
            inode: meta.ino(),
        };
        this.check()?;
        Ok(this)
    }
    fn check(&self) -> Result<()> {
        let meta = fs::symlink_metadata(&self.path).map_err(|e| e.to_string())?;
        if !meta.is_file()
            || meta.dev() != self.device
            || meta.ino() != self.inode
            || meta.nlink() != 1
            || meta.permissions().mode() & 0o7777 != 0o500
        {
            return Err("original composed fixture identity or mode differs".into());
        }
        check_image(&self.path, &self.directory, &self.bytes)
    }
    fn observe(&self, s: &[A]) -> Result<ComposedTypedObservation> {
        if s.len() > self.kind.growth() {
            return Err("physical composed observation exceeds exact bound".into());
        }
        self.check()?;
        let observed = model_closed_composed_typed_elf(&self.bytes, FUEL, &self.desc, s);
        self.check()?;
        observed
    }
    fn literal_observe(&self, s: &[A]) -> Result<ComposedTypedObservation> {
        let (status, consumed) = self.kind.literal(s)?;
        let actual = self.observe(s)?;
        literal_releases(&actual, s, self.kind.factory(), self.kind.repeated())?;
        if actual.elf.exit != status
            || actual.elf.exit_arg != u64::from(status)
            || actual.allocations_consumed != consumed
            || actual.unused_allocations != s.len() - consumed
        {
            return Err(
                "decoded composed result differs from independent literal expectations".into(),
            );
        }
        Ok(actual)
    }
    fn check_history(&self, s: &[A]) -> Result<Option<Complete>> {
        let logical = s.iter().copied().map(response).collect::<Vec<_>>();
        let graph = self.plan.graph();
        let source = run_module(
            graph.verified_module().module(),
            &logical,
            ir::MAX_WORK as u64,
        )
        .map_err(|e| format!("composed physical source history: {e:?}"))?;
        match source.completion {
            ModuleCompletion::Returned(Some(Value::U8(_))) => {
                let expected = self.kind.literal(s)?;
                let fact = compare_one(self.plan, &self.desc, s, |schedule| {
                    self.literal_observe(schedule)
                })?;
                if (fact.status, fact.consumed) != expected {
                    return Err("matched composed history differs from literal".into());
                }
                Ok(Some(fact))
            }
            ModuleCompletion::Incomplete(Incomplete::MissingReserveResponse) => {
                if self.kind.literal(s).is_ok() || source.reserves_consumed != s.len() {
                    return Err("composed incomplete source differs from literal".into());
                }
                let byte = evaluate_composed_byte_graph(graph, &logical);
                if !matches!(
                    byte.completion,
                    ComposedByteCompletion::Stopped {
                        error: rable_logic::SequenceByteError::MissingResponse,
                        ..
                    }
                ) || byte.responses_consumed != s.len()
                {
                    return Err("composed incomplete byte history differs".into());
                }
                let mut called = false;
                let compare = compare_one(self.plan, &self.desc, s, |_| {
                    called = true;
                    Err("unexpected incomplete decoder callback".into())
                });
                if called || compare.is_ok() {
                    return Err("composed incomplete source reached complete comparator".into());
                }
                let error = self
                    .observe(s)
                    .err()
                    .ok_or("incomplete composed schedule produced successful observation")?;
                let expected = "resource fixture allocation schedule exhausted (inconclusive)";
                if error != expected
                    && !error
                        .strip_prefix(expected)
                        .and_then(|s| s.strip_prefix(" at 0x"))
                        .and_then(|s| s.strip_suffix(" (Syscall)"))
                        .is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_hexdigit()))
                {
                    return Err(format!(
                        "unexpected exact composed exhaustion rejection: {error}"
                    ));
                }
                Ok(None)
            }
            _ => Err("nonordinary composed source history".into()),
        }
    }
    fn changed_metadata_rejected(&self) -> Result<()> {
        let schedule = vec![A::Available; self.kind.growth()];
        let mut changed = self.desc.clone();
        let frame = changed
            .frames
            .iter_mut()
            .find(|f| f.function == self.plan.entry())
            .ok_or("composed physical descriptor main absent")?;
        frame
            .markers
            .retain(|m| m.phase != ComposedTypedPhase::Resume);
        if descriptor(self.plan, &changed).is_ok() {
            return Err("changed composed metadata passed exact source descriptor check".into());
        }
        self.check()?;
        let rejected = model_closed_composed_typed_elf(&self.bytes, FUEL, &changed, &schedule);
        self.check()?;
        if rejected.is_ok() {
            return Err("changed composed metadata passed decoder".into());
        }
        let excess = vec![A::Available; self.kind.growth() + 1];
        let mut called = false;
        if compare_one(self.plan, &self.desc, &excess, |_| {
            called = true;
            Err("unexpected excess callback".into())
        })
        .is_ok()
            || called
            || self.observe(&excess).is_ok()
        {
            return Err("excess composed schedule was accepted".into());
        }
        Ok(())
    }
}

/// Only a full exact proof/reference/byte/decoded match, including all
/// complete schedules and every shorter prefix, issues this private gate.
struct NativeReady<'a, 'p, 'g> {
    fixture: &'a Retained<'p, 'g>,
}
impl<'a, 'p, 'g> NativeReady<'a, 'p, 'g> {
    fn new(fixture: &'a Retained<'p, 'g>) -> Result<Self> {
        fixture.check()?;
        descriptor(fixture.plan, &fixture.desc)?;
        let k = fixture.kind.growth();
        let mut covered = Vec::new();
        let mut complete = 0;
        for n in 0..=k {
            for s in schedules(n) {
                let fact = fixture.check_history(&s)?;
                if n == k {
                    let fact = fact.ok_or("full composed schedule incomplete")?;
                    if s.iter().all(|a| *a == A::Available) && fact.status != NORMAL {
                        return Err("normal composed literal status differs".into());
                    }
                    complete += 1;
                    if !covered.contains(&fact.proof) {
                        covered.push(fact.proof);
                    }
                }
            }
        }
        if complete != 1usize << k
            || !fixture
                .plan
                .graph()
                .verified_module()
                .observations()
                .iter()
                .all(|p| covered.contains(p))
        {
            return Err("composed full response/proof coverage differs".into());
        }
        fixture.changed_metadata_rejected()?;
        fixture.check()?;
        Ok(Self { fixture })
    }
    fn run(self) -> Result<u8> {
        self.fixture.check()?;
        let result = run_original(&self);
        self.fixture.check()?;
        let actual = result?;
        if actual != NORMAL {
            return Err(format!(
                "composed physical normal exit {actual}, expected {NORMAL}"
            ));
        }
        Ok(actual)
    }
}
fn file_length(path: &Path) -> Option<u64> {
    let meta = fs::symlink_metadata(path).ok()?;
    meta.is_file().then_some(meta.len())
}
// Sole physical command path for the exact trusted fixture. Observe normal
// exit and untouched stdio only; no claim of host heap or runtime trace.
fn run_original(gate: &NativeReady<'_, '_, '_>) -> Result<u8> {
    let f = gate.fixture;
    let dir = tempfile::tempdir_in(f.directory.path()).map_err(|e| e.to_string())?;
    let stdin = dir.path().join("stdin");
    let stdout = dir.path().join("stdout");
    let stderr = dir.path().join("stderr");
    fs::write(&stdin, INPUT).map_err(|e| e.to_string())?;
    fs::write(&stdout, []).map_err(|e| e.to_string())?;
    fs::write(&stderr, []).map_err(|e| e.to_string())?;
    let mut input = fs::File::open(&stdin).map_err(|e| e.to_string())?;
    let output = fs::OpenOptions::new()
        .write(true)
        .open(&stdout)
        .map_err(|e| e.to_string())?;
    let err = fs::OpenOptions::new()
        .write(true)
        .open(&stderr)
        .map_err(|e| e.to_string())?;
    let deadline = Instant::now() + CHILD_LIMIT;
    let mut child = Command::new("/usr/bin/prlimit")
        .args(["--core=0:0", "--fsize=4096:4096", "--"])
        .arg(&f.path)
        .env_clear()
        .env("PATH", "")
        .current_dir(dir.path())
        .stdin(input.try_clone().map_err(|e| e.to_string())?)
        .stdout(output)
        .stderr(err)
        .spawn()
        .map_err(|e| e.to_string())?;
    let status = loop {
        let intact = file_length(&stdin) == Some(INPUT.len() as u64)
            && file_length(&stdout) == Some(0)
            && file_length(&stderr) == Some(0);
        match child.try_wait() {
            Ok(Some(s)) if intact && Instant::now() < deadline => break s,
            Ok(None) if intact && Instant::now() < deadline => {
                std::thread::sleep(Duration::from_millis(1))
            }
            _ => {
                let _ = child.kill();
                let _ = child.wait();
                return Err("composed physical child failed or exceeded time/stdio bounds".into());
            }
        }
    };
    if file_length(&stdin) != Some(INPUT.len() as u64)
        || file_length(&stdout) != Some(0)
        || file_length(&stderr) != Some(0)
        || input.stream_position().map_err(|e| e.to_string())? != 0
        || fs::read(&stdin).map_err(|e| e.to_string())? != INPUT
        || Instant::now() >= deadline
    {
        return Err("composed physical stdio/deadline differs".into());
    }
    status
        .code()
        .and_then(|n| u8::try_from(n).ok())
        .ok_or_else(|| format!("composed physical abnormal exit: {status:?}"))
}
fn run_fixture(kind: ExactFixture) {
    let module = lower(&kind.source());
    let proof = verify_sequence_module(&module).unwrap();
    let graph = prepare_composed_byte_graph(&proof).unwrap();
    let plan = prepare_composed_typed_machine_layout(&graph).unwrap();
    let retained = Retained::new(kind, &plan).unwrap();
    let ready = NativeReady::new(&retained).unwrap();
    assert_eq!(ready.run().unwrap(), NORMAL);
}
#[test]
fn private_composed_take_native_after_exact_model_gate() {
    run_fixture(ExactFixture::Take);
}
#[test]
fn private_composed_fresh_native_after_exact_model_gate() {
    run_fixture(ExactFixture::Fresh);
}
#[test]
fn private_composed_repeated_native_after_exact_model_gate() {
    run_fixture(ExactFixture::Repeated);
}
#[test]
fn private_composed_nominal_native_after_exact_model_gate() {
    run_fixture(ExactFixture::Nominal);
}
#[test]
fn private_composed_native_gate_rejects_changed_original_without_launch() {
    use std::io::Write;
    let module = lower(TAKE);
    let proof = verify_sequence_module(&module).unwrap();
    let graph = prepare_composed_byte_graph(&proof).unwrap();
    let plan = prepare_composed_typed_machine_layout(&graph).unwrap();
    let f = Retained::new(ExactFixture::Take, &plan).unwrap();
    fs::set_permissions(&f.path, fs::Permissions::from_mode(0o600)).unwrap();
    fs::OpenOptions::new()
        .append(true)
        .open(&f.path)
        .unwrap()
        .write_all(&[0])
        .unwrap();
    fs::set_permissions(&f.path, fs::Permissions::from_mode(0o500)).unwrap();
    assert!(NativeReady::new(&f).is_err());
}
