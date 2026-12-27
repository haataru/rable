//! Controlled normal exits of exact private mutation regressions.
//! Every proof/reference/byte/decoder observation and the literal expectations
//! first agree on the separately linked original. No model-image conversion,
//! arbitrary source/path, public export, or physical allocation-trace claim.
use super::super::{compile_mutation_runtime, object_model, read_image};
use super::*;
use crate::{link_parts, typed_sequence_kernel::check_image};
use rable_semantics::model_closed_typed_mutation_elf;
use std::{
    fs,
    io::Seek,
    os::unix::fs::{FileExt, MetadataExt, PermissionsExt},
    path::{Path, PathBuf},
    process::Command,
    time::{Duration, Instant},
};

const INPUT: &[u8] = b"unused private typed mutation fixture input";
const CHILD_LIMIT: Duration = Duration::from_secs(5);
const FUEL: u64 = 5_000_000;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ExactFixture {
    Pop,
    Replace,
    Mixed,
}
impl ExactFixture {
    fn source(self) -> &'static str {
        match self {
            Self::Pop => POP,
            Self::Replace => REPLACE,
            Self::Mixed => MIXED,
        }
    }
    fn profile(self) -> rable_logic::TypedMutationProfile {
        match self {
            Self::Pop => rable_logic::TypedMutationProfile::Pop,
            Self::Replace => rable_logic::TypedMutationProfile::Replace,
            Self::Mixed => rable_logic::TypedMutationProfile::Mixed,
        }
    }
    fn normal(self) -> u8 {
        match self {
            Self::Pop => 73,
            Self::Replace => 42,
            Self::Mixed => 41,
        }
    }
    fn growth(self) -> usize {
        if self == Self::Mixed { 1 } else { 3 }
    }
    fn facts(self, schedule: &[A]) -> R<(u8, usize)> {
        if self == Self::Mixed {
            return match schedule {
                [A::Available] => Ok((41, 1)),
                [A::Denied] => Ok((17, 1)),
                _ => Err("literal combined mutation history incomplete or outside bound".into()),
            };
        }
        match schedule {
            [A::Denied, ..] if schedule.len() <= 3 => Ok((17, 1)),
            [A::Available, _, _] => Ok((self.normal(), 3)),
            _ => Err("literal mutation history incomplete or outside bound".into()),
        }
    }
}

/// Separate original image restricted to the literal verified module and
/// exact mutation profile. Never changes the existing 0400 model artifact.
struct Retained<'p, 'g> {
    kind: ExactFixture,
    plan: &'p PreparedTypedMutationMachineLayout<'g>,
    bytes: Vec<u8>,
    frame: TypedMutationFixtureFrame,
    directory: tempfile::TempDir,
    path: PathBuf,
    held: fs::File,
    device: u64,
    inode: u64,
}
impl<'p, 'g> Retained<'p, 'g> {
    fn new(kind: ExactFixture, plan: &'p PreparedTypedMutationMachineLayout<'g>) -> R<Self> {
        let source = ir::lower_module(
            &rable_syntax::parse(kind.source())
                .map_err(|e| format!("literal mutation parse: {e:?}"))?,
        )
        .map_err(|e| format!("literal mutation lower: {e:?}"))?;
        if plan.verified_module().module() != &source
            || plan.profile() != kind.profile()
            || plan.capacity_limit() != 64
            || plan.max_growth_responses() != kind.growth()
        {
            return Err("physical mutation gate requires exact verified source and profile".into());
        }
        let (object, captured) = object_model(
            plan,
            "rable-private-mutation-regression",
            plan.required_primitives(),
        )?;
        let runtime = compile_mutation_runtime(plan.profile())?;
        let directory = tempfile::tempdir().map_err(|e| e.to_string())?;
        let path = directory.path().join("private-mutation-regression");
        link_parts(&object, Some(&runtime), None, &path)?;
        fs::set_permissions(&path, fs::Permissions::from_mode(0o500)).map_err(|e| e.to_string())?;
        let path = fs::canonicalize(path).map_err(|e| e.to_string())?;
        let bytes = read_image(&path)?;
        captured.bind(&bytes, true)?;
        check_descriptor(plan, &captured.frame)?;
        let meta = fs::symlink_metadata(&path).map_err(|e| e.to_string())?;
        let held = fs::File::open(&path).map_err(|e| e.to_string())?;
        let result = Self {
            kind,
            plan,
            bytes,
            frame: captured.frame,
            directory,
            path,
            held,
            device: meta.dev(),
            inode: meta.ino(),
        };
        result.check()?;
        Ok(result)
    }
    fn check(&self) -> R<()> {
        let exact_meta = |meta: &fs::Metadata| {
            meta.is_file()
                && meta.dev() == self.device
                && meta.ino() == self.inode
                && meta.nlink() == 1
                && meta.len() == self.bytes.len() as u64
                && meta.permissions().mode() & 0o7777 == 0o500
        };
        let meta = fs::symlink_metadata(&self.path).map_err(|e| e.to_string())?;
        if !exact_meta(&meta) || !exact_meta(&self.held.metadata().map_err(|e| e.to_string())?) {
            return Err("original mutation fixture identity or mode differs".into());
        }
        // Keep the original open read-only until after the controlled
        // process. Inode reuse cannot substitute a different linked image.
        let mut held_bytes = vec![0u8; self.bytes.len()];
        self.held
            .read_exact_at(&mut held_bytes, 0)
            .map_err(|e| e.to_string())?;
        if held_bytes != self.bytes
            || !exact_meta(&self.held.metadata().map_err(|e| e.to_string())?)
        {
            return Err("held mutation fixture bytes or identity differ".into());
        }
        check_image(&self.path, &self.directory, &self.bytes)
    }
    fn model(
        &self,
        frame: &TypedMutationFixtureFrame,
        schedule: &[A],
    ) -> R<TypedMutationObservation> {
        self.check()?;
        let result = model_closed_typed_mutation_elf(&self.bytes, FUEL, frame, schedule);
        self.check()?;
        result
    }
    fn observe(&self, schedule: &[A]) -> R<TypedMutationObservation> {
        if schedule.len() > self.kind.growth() {
            return Err("physical mutation schedule outside sealed bound".into());
        }
        self.model(&self.frame, schedule)
    }
    fn literal_observe(&self, schedule: &[A]) -> R<TypedMutationObservation> {
        // Missing responses are not ordinary completion; allow the exact
        // decoder exhaustion to propagate unchanged to compare_all.
        let actual = self.observe(schedule)?;
        let (status, consumed) = self.kind.facts(schedule)?;
        if self.kind == ExactFixture::Mixed {
            mixed_literal(schedule, &actual)?;
        } else {
            literal(schedule, &actual, self.kind == ExactFixture::Pop)?;
        }
        if actual.elf.exit_arg != u64::from(status)
            || actual.elf.exit != status
            || actual.allocations_consumed != consumed
            || actual.unused_allocations != schedule.len() - consumed
        {
            return Err("decoded physical mutation fixture differs from literal history".into());
        }
        Ok(actual)
    }
    fn mixed_negatives(&self) -> R<()> {
        let available = [A::Available];
        for schedule in [&available[..0], &[A::Available; 2][..]] {
            let mut called = false;
            if compare_case(self.plan, &self.frame, schedule, |_| {
                called = true;
                Err("unexpected mixed incomplete/excess callback".into())
            })
            .is_ok()
                || called
            {
                return Err("mixed mutation incomplete/excess callback consulted".into());
            }
        }
        if self.observe(&[A::Available; 2]).err().as_deref()
            != Some("physical mutation schedule outside sealed bound")
        {
            return Err("mixed oversized history did not fail before decoding".into());
        }
        // Each added primitive must retain its exact per-site role in the
        // separately bound descriptor and in the decoded observation.
        for primitive in [P::Write, P::TruncateTail] {
            let mut changed = self.frame.clone();
            let site = changed
                .calls
                .iter_mut()
                .find(|c| c.primitive == primitive)
                .ok_or("mixed primitive call absent")?;
            site.ordinal ^= 1;
            if check_descriptor(self.plan, &changed).is_ok()
                || self.model(&changed, &available).is_ok()
            {
                return Err("mixed mutated call descriptor accepted".into());
            }
            let mut forged = self.literal_observe(&available)?;
            let event = forged
                .events
                .iter_mut()
                .find(|e| e.site.primitive == primitive)
                .ok_or("mixed decoded primitive absent")?;
            event.second_argument = Some(999);
            if compare_case(self.plan, &self.frame, &available, |_| Ok(forged.clone())).is_ok() {
                return Err("mixed fabricated ABI argument accepted".into());
            }
        }
        self.check()
    }
    fn negative_observations(&self) -> R<()> {
        if self.kind == ExactFixture::Mixed {
            return self.mixed_negatives();
        }
        let available = [A::Available; 3];
        for schedule in [
            &available[..0],
            &available[..1],
            &available[..2],
            &[A::Available; 4][..],
        ] {
            let mut called = false;
            if compare_case(self.plan, &self.frame, schedule, |_| {
                called = true;
                Err("unexpected incomplete/excess callback".into())
            })
            .is_ok()
                || called
            {
                return Err(
                    "incomplete/excess mutation comparator consulted decoded result".into(),
                );
            }
        }
        if self.observe(&[A::Available; 4]).err().as_deref()
            != Some("physical mutation schedule outside sealed bound")
            || self.model(&self.frame, &[A::Available; 4]).err().as_deref()
                != Some("mutation observation exceeds fixed budget")
        {
            return Err("excess mutation history not rejected at exact bound".into());
        }
        // Actual original bytes are never changed by these negative checks.
        for variant in 0..3 {
            let mut changed = self.frame.clone();
            match variant {
                0 => {
                    changed
                        .markers
                        .iter_mut()
                        .find(|m| m.outcome == O::Some)
                        .ok_or("mutation Some marker absent")?
                        .value = 0
                }
                1 => {
                    let local = changed.owners.first().ok_or("mutation owner absent")?.local;
                    changed
                        .owners
                        .get_mut(1)
                        .ok_or("mutation peer owner absent")?
                        .local = local;
                }
                2 => {
                    let site = changed
                        .calls
                        .iter_mut()
                        .find(|c| matches!(c.primitive, P::Write | P::TruncateTail))
                        .ok_or("mutation extra call absent")?;
                    site.ordinal = site.ordinal.wrapping_add(1);
                }
                _ => return Err("unknown mutation validation case".into()),
            }
            if check_descriptor(self.plan, &changed).is_ok()
                || self.model(&changed, &available).is_ok()
            {
                return Err("changed mutation descriptor was accepted".into());
            }
        }
        let mut forged = self.literal_observe(&available)?;
        forged
            .events
            .iter_mut()
            .find(|e| matches!(e.site.primitive, P::Write | P::TruncateTail))
            .ok_or("mutation actual extra call absent")?
            .second_argument = Some(999);
        if compare_case(self.plan, &self.frame, &available, |_| Ok(forged.clone())).is_ok() {
            return Err("forged actual mutation ABI argument was accepted".into());
        }
        self.check()
    }
}

/// Only complete matching histories on exactly this unchanged linked
/// original can issue the private normal-exit gate.
struct NativeReady<'a, 'p, 'g> {
    fixture: &'a Retained<'p, 'g>,
}
impl<'a, 'p, 'g> NativeReady<'a, 'p, 'g> {
    fn new(fixture: &'a Retained<'p, 'g>) -> R<Self> {
        fixture.check()?;
        let histories = compare_all(fixture.plan, &fixture.frame, |s| fixture.literal_observe(s))
            .map_err(|why| why.to_string())?;
        let k = fixture.kind.growth();
        let short = if fixture.kind == ExactFixture::Mixed {
            (0, 1)
        } else {
            (3, 4)
        };
        if (histories.shorter_complete, histories.shorter_incomplete) != short {
            return Err("physical mutation short history coverage differs".into());
        }
        let histories = histories.full;
        let mut masks = BTreeSet::new();
        for h in histories {
            let mask = h
                .schedule
                .iter()
                .fold(0u8, |mask, a| mask * 2 + u8::from(*a == A::Available));
            if h.schedule.len() != k
                || !masks.insert(mask)
                || (h.status, h.consumed) != fixture.kind.facts(&h.schedule)?
                || (usize::from(mask) == (1usize << k) - 1 && h.status != fixture.kind.normal())
            {
                return Err("physical mutation full history differs from exact literal".into());
            }
        }
        // compare_all itself requires exact proof coverage and every shorter
        // complete or specifically incomplete source/byte/decoded history.
        if masks.len() != 1usize << k {
            return Err("physical mutation complete coverage differs".into());
        }
        fixture.negative_observations()?;
        fixture.check()?;
        Ok(Self { fixture })
    }
    fn run(self) -> R<u8> {
        self.fixture.check()?;
        let result = run_original(&self);
        self.fixture.check()?;
        let actual = result?;
        if actual != self.fixture.kind.normal() {
            return Err(format!(
                "physical mutation normal result {actual}, expected {}",
                self.fixture.kind.normal()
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
// exit and untouched stdio only; no claim of physical allocator/heap trace.
fn run_original(gate: &NativeReady<'_, '_, '_>) -> R<u8> {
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
    f.check()?;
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
                return Err("physical mutation child failed or exceeded time/stdio bounds".into());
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
        return Err("physical mutation stdio/deadline differs".into());
    }
    status
        .code()
        .and_then(|n| u8::try_from(n).ok())
        .ok_or_else(|| format!("physical mutation abnormal exit: {status:?}"))
}

#[test]
fn private_signed_scalar_pop_normal_after_exact_model_gate() {
    let proof = proof(POP);
    let graph = prepare_byte_pop_graph(&proof).unwrap();
    let plan = prepare_typed_pop_machine_layout(&graph).unwrap();
    let fixture = Retained::new(ExactFixture::Pop, &plan).unwrap();
    assert_eq!(NativeReady::new(&fixture).unwrap().run().unwrap(), 73);
}
#[test]
fn private_nominal_replace_normal_after_exact_model_gate() {
    let proof = proof(REPLACE);
    let graph = prepare_byte_replace_graph(&proof).unwrap();
    let plan = prepare_typed_replace_machine_layout(&graph).unwrap();
    let fixture = Retained::new(ExactFixture::Replace, &plan).unwrap();
    assert_eq!(NativeReady::new(&fixture).unwrap().run().unwrap(), 42);
}
#[test]
fn private_mutation_gate_rejects_wrong_fixture_and_changed_original_without_launch() {
    let proof = proof(POP);
    let graph = prepare_byte_pop_graph(&proof).unwrap();
    let plan = prepare_typed_pop_machine_layout(&graph).unwrap();
    assert!(Retained::new(ExactFixture::Replace, &plan).is_err());
    let fixture = Retained::new(ExactFixture::Pop, &plan).unwrap();
    // Identical replacement bytes, different inode. Test owns both paths.
    let replacement = fixture.directory.path().join("replacement");
    fs::write(&replacement, &fixture.bytes).unwrap();
    fs::set_permissions(&replacement, fs::Permissions::from_mode(0o500)).unwrap();
    fs::rename(replacement, &fixture.path).unwrap();
    assert!(NativeReady::new(&fixture).is_err());
    // A separate fresh original retains inode but has changed content.
    let fixture = Retained::new(ExactFixture::Pop, &plan).unwrap();
    use std::io::Write;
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

#[test]
fn private_mutation_normal_gates_complete_without_launch() {
    let pop = proof(POP);
    let pop_graph = prepare_byte_pop_graph(&pop).unwrap();
    let pop_plan = prepare_typed_pop_machine_layout(&pop_graph).unwrap();
    let pop_fixture = Retained::new(ExactFixture::Pop, &pop_plan).unwrap();
    assert!(NativeReady::new(&pop_fixture).is_ok());
    let replace = proof(REPLACE);
    let replace_graph = prepare_byte_replace_graph(&replace).unwrap();
    let replace_plan = prepare_typed_replace_machine_layout(&replace_graph).unwrap();
    let replace_fixture = Retained::new(ExactFixture::Replace, &replace_plan).unwrap();
    assert!(NativeReady::new(&replace_fixture).is_ok());
}

#[test]
fn private_mixed_physical_gate_matches_exact_original_without_launch() {
    use rable_logic::{prepare_byte_mixed_graph, prepare_typed_mixed_machine_layout};
    let checked = proof(MIXED);
    let graph = prepare_byte_mixed_graph(&checked).unwrap();
    let plan = prepare_typed_mixed_machine_layout(&graph).unwrap();
    assert!(Retained::new(ExactFixture::Pop, &plan).is_err());
    let fixture = Retained::new(ExactFixture::Mixed, &plan).unwrap();
    assert!(NativeReady::new(&fixture).is_ok());
    fs::set_permissions(&fixture.path, fs::Permissions::from_mode(0o400)).unwrap();
    assert!(NativeReady::new(&fixture).is_err());
    let fixture = Retained::new(ExactFixture::Mixed, &plan).unwrap();
    let replaced = fixture.directory.path().join("replacement");
    fs::write(&replaced, &fixture.bytes).unwrap();
    fs::set_permissions(&replaced, fs::Permissions::from_mode(0o500)).unwrap();
    fs::rename(replaced, &fixture.path).unwrap();
    assert!(NativeReady::new(&fixture).is_err());
    let fixture = Retained::new(ExactFixture::Mixed, &plan).unwrap();
    use std::io::Write;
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

#[test]
#[ignore = "controlled Linux child: explicitly run only after private same-image model gate review"]
fn private_mixed_mutation_normal_after_exact_model_gate() {
    use rable_logic::{prepare_byte_mixed_graph, prepare_typed_mixed_machine_layout};
    let checked = proof(MIXED);
    let graph = prepare_byte_mixed_graph(&checked).unwrap();
    let plan = prepare_typed_mixed_machine_layout(&graph).unwrap();
    let fixture = Retained::new(ExactFixture::Mixed, &plan).unwrap();
    assert_eq!(NativeReady::new(&fixture).unwrap().run().unwrap(), 41);
}
