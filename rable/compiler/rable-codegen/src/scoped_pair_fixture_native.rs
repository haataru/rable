//! Exact fixed physical fixture only. No path argument, model-image
//! promotion, publication, other source, or arbitrary schedule host test.
use super::*;
use rable_logic::{
    ComposedByteCompletion, SequenceByteError, evaluate_scoped_loan_byte_graph,
    prepare_scoped_loan_byte_graph, prepare_scoped_pair_machine_layout, verify_sequence_module,
};
use rable_mir::owned_sequence as owned;
use rable_semantics::{
    ResourceFixtureAllocation as A,
    owned_sequence_reference::{Incomplete, ModuleCompletion, run_module},
    resource_reference::ReserveResponse as R,
};
use std::{
    io::Seek,
    os::unix::fs::{FileExt, MetadataExt, PermissionsExt, symlink},
    process::Command,
    time::{Duration, Instant},
};
const INPUT: &[u8] = b"pair loan fixture: untouched";
const LIMIT: Duration = Duration::from_secs(5);
const NORMAL: u8 = 42;

struct Original<'p, 'g> {
    plan: &'p PreparedScopedPairMachineLayout<'g>,
    descriptor: PairMachinePlan,
    dir: tempfile::TempDir,
    path: std::path::PathBuf,
    bytes: Vec<u8>,
    original: fs::File,
}
fn source() -> Result<owned::SequenceModule, String> {
    owned::lower_module(&rable_syntax::parse(SOURCE).map_err(|e| format!("{e:?}"))?)
        .map_err(|e| format!("{e:?}"))
}
impl<'p, 'g> Original<'p, 'g> {
    fn new(plan: &'p PreparedScopedPairMachineLayout<'g>) -> Result<Self, String> {
        let verified = plan.graph().verified_module();
        if verified.module() != &source()?
            || plan.capacity_limit() != CAP
            || plan.max_growth_responses() != 2
            || plan.max_depth() != 2
            || plan.max_activations() != 2
        {
            return Err("pair physical fixture requires exact proved source and bounds".into());
        }
        // Re-seal the complete bidirectional proof-coverage relation from this
        // exact verified graph. No native launch or machine result substitutes
        // for full proof coverage in the prepared graph and layout.
        let graph = prepare_scoped_loan_byte_graph(verified).map_err(|e| format!("{e:?}"))?;
        let checked = prepare_scoped_pair_machine_layout(&graph).map_err(|e| format!("{e:?}"))?;
        if checked.max_growth_responses() != 2 || checked.frames().len() != plan.frames().len() {
            return Err("pair proof coverage differs".into());
        }
        let (obj, captured) = object_pair(plan)?;
        let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
        fs::set_permissions(dir.path(), fs::Permissions::from_mode(0o700))
            .map_err(|e| e.to_string())?;
        let path = dir.path().join("fixed-pair-loan-original");
        let runtime = buffer_link::compile_buffer_runtime(false, false)?;
        link_parts(&obj, Some(&runtime), None, &path)?;
        fs::set_permissions(&path, fs::Permissions::from_mode(0o500)).map_err(|e| e.to_string())?;
        let path = fs::canonicalize(path).map_err(|e| e.to_string())?;
        let bytes = read_image(&path)?;
        for c in &captured {
            c.bind(&bytes, plan.entry(), true)?;
        }
        let descriptor = descriptor(plan, captured)?;
        let original = fs::File::open(&path).map_err(|e| e.to_string())?;
        let this = Self {
            plan,
            descriptor,
            dir,
            path,
            bytes,
            original,
        };
        this.check()?;
        Ok(this)
    }
    fn check(&self) -> Result<(), String> {
        let meta = fs::symlink_metadata(&self.path).map_err(|e| e.to_string())?;
        let retained = self.original.metadata().map_err(|e| e.to_string())?;
        if !meta.is_file()
            || meta.dev() != retained.dev()
            || meta.ino() != retained.ino()
            || meta.nlink() != 1
            || retained.nlink() != 1
            || retained.len() != self.bytes.len() as u64
            || retained.permissions().mode() & 0o7777 != 0o500
            || meta.permissions().mode() & 0o7777 != 0o500
        {
            return Err("original pair image identity/mode differs".into());
        }
        let mut held = vec![0; self.bytes.len()];
        self.original
            .read_exact_at(&mut held, 0)
            .map_err(|e| e.to_string())?;
        if held != self.bytes {
            return Err("retained pair image bytes differ".into());
        }
        check_image(&self.path, &self.dir, &self.bytes)
    }
    fn observe(&self, choices: &[A]) -> Result<PairMachineObservation, String> {
        self.check()?;
        let result = model_closed_scoped_pair_elf(&self.bytes, FUEL, &self.descriptor, choices);
        self.check()?;
        result
    }
    fn compare(&self, choices: &[A]) -> Result<Option<u8>, String> {
        if choices.len() > 2 {
            return Err("pair allocation history outside bound".into());
        }
        let logical = choices
            .iter()
            .map(|r| {
                if *r == A::Denied {
                    R::Denied
                } else {
                    R::Available
                }
            })
            .collect::<Vec<_>>();
        let byte = evaluate_scoped_loan_byte_graph(self.plan.graph(), &logical);
        let reference = run_module(
            self.plan.graph().verified_module().module(),
            &logical,
            owned::MAX_WORK as u64,
        )
        .map_err(|e| format!("{e:?}"))?;
        super::super::scoped_loan_fixture::compare_reference_graph(
            self.plan.graph(),
            &byte,
            &reference,
        )?;
        if choices.len() < 2 {
            exact_shorter(self.plan, &logical, &byte)?;
        }
        let actual = self.observe(choices);
        match byte.completion {
            ComposedByteCompletion::Returned(status) => {
                let expected = match choices {
                    [A::Denied, ..] => 17,
                    [A::Available, _] => NORMAL,
                    _ => return Err("unexpected complete short pair path".into()),
                };
                let consumed = if expected == 17 { 1 } else { 2 };
                if status != expected
                    || byte.responses_consumed != consumed
                    || byte.unused_responses != choices.len() - consumed
                    || reference.reserves_consumed != consumed
                    || reference.completion
                        != ModuleCompletion::Returned(Some(owned::Value::U8(status)))
                    || !byte.live.is_empty()
                    || !reference.live.is_empty()
                {
                    return Err("fixed pair literal/reference disagrees".into());
                }
                let observed = actual?;
                compare_pair(self.plan, &self.descriptor, &byte, &observed, status)?;
                if status == NORMAL {
                    let [start, end] = observed.packets.as_slice() else {
                        return Err("fixed pair requires one whole loan packet".into());
                    };
                    let [returned] = observed.hidden_returns.as_slice() else {
                        return Err("fixed pair requires one hidden two-token return".into());
                    };
                    if start.binding != end.binding
                        || start.binding.identities != returned.identities
                        || start.snapshots[0] != end.snapshots[0]
                        || start.snapshots[0].bytes != 321i16.to_le_bytes()
                        || (choices[1] == A::Available
                            && end.snapshots[1].bytes != (-123i16).to_le_bytes())
                        || (choices[1] == A::Denied && start.snapshots[1] != end.snapshots[1])
                    {
                        return Err("fixed pair packet literal identity/value differs".into());
                    }
                } else if !observed.packets.is_empty() || !observed.hidden_returns.is_empty() {
                    return Err("denied first reserve reached loan packet".into());
                }
                Ok(Some(status))
            }
            ComposedByteCompletion::Stopped {
                error: SequenceByteError::MissingResponse,
                ..
            } => {
                if choices.len() == 2
                    || matches!(choices.first(), Some(A::Denied))
                    || reference.completion
                        != ModuleCompletion::Incomplete(Incomplete::MissingReserveResponse)
                {
                    return Err("unexpected pair incomplete path".into());
                }
                let e = actual
                    .err()
                    .ok_or("short pair history decoded as complete")?;
                let expected = "resource fixture allocation schedule exhausted (inconclusive)";
                if e != expected
                    && !e
                        .strip_prefix(expected)
                        .and_then(|s| s.strip_prefix(" at 0x"))
                        .and_then(|s| s.strip_suffix(" (Syscall)"))
                        .is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_hexdigit()))
                {
                    return Err(format!("wrong pair exhaustion: {e}"));
                }
                Ok(None)
            }
            other => Err(format!("nonordinary pair completion: {other:?}")),
        }
    }
}
/// Construction requires the identical retained original for all complete
/// and shorter histories, after the exact source's bidirectional verified
/// coverage has been sealed independently. This private token is consumed.
struct Ready<'a, 'p, 'g> {
    original: &'a Original<'p, 'g>,
}
impl<'a, 'p, 'g> Ready<'a, 'p, 'g> {
    fn new(original: &'a Original<'p, 'g>) -> Result<Self, String> {
        original.check()?;
        let mut complete = 0;
        let mut shorter = 0;
        for len in 0..=2 {
            for mask in 0..(1usize << len) {
                let choices = (0..len)
                    .map(|i| {
                        if mask & (1 << i) == 0 {
                            A::Denied
                        } else {
                            A::Available
                        }
                    })
                    .collect::<Vec<_>>();
                let result = original.compare(&choices)?;
                if len == 2 {
                    if result.is_none() {
                        return Err("full pair history incomplete".into());
                    }
                    complete += 1;
                } else {
                    shorter += 1;
                }
            }
        }
        if (complete, shorter) != (4, 3) {
            return Err("pair model coverage differs".into());
        }
        let mut bad = original.descriptor.clone();
        let frame = bad
            .frames
            .iter_mut()
            .find(|f| f.function == bad.entry)
            .ok_or("missing pair entry")?;
        let call = frame.calls.first_mut().ok_or("missing pair call")?;
        call.lenders[1] = call.lenders[0];
        original.check()?;
        if model_closed_scoped_pair_elf(&original.bytes, FUEL, &bad, &[A::Available; 2]).is_ok() {
            return Err("duplicate pair lender accepted".into());
        }
        let mut bad = original.descriptor.clone();
        bad.frames
            .iter_mut()
            .find(|f| matches!(f.abi, PairMachineAbi::UnitPair(_)))
            .ok_or("missing pair helper")?
            .edges
            .clear();
        if model_closed_scoped_pair_elf(&original.bytes, FUEL, &bad, &[A::Available; 2]).is_ok() {
            return Err("missing pair marker accepted".into());
        }
        if original.compare(&[A::Available; 3]).is_ok() {
            return Err("excess pair history accepted".into());
        }
        original.check()?;
        Ok(Self { original })
    }
    fn run(self) -> Result<u8, String> {
        self.original.check()?;
        let result = run_original(&self);
        self.original.check()?;
        let status = result?;
        if status != NORMAL {
            return Err(format!("fixed pair host exit {status}, expected {NORMAL}"));
        }
        Ok(status)
    }
}
fn file_len(p: &Path) -> Option<u64> {
    let m = fs::symlink_metadata(p).ok()?;
    m.is_file().then_some(m.len())
}
// Sole native command route. This exact fixture is benign; actual Linux
// observation establishes only normal exit and untouched stdio.
fn run_original(gate: &Ready<'_, '_, '_>) -> Result<u8, String> {
    let f = gate.original;
    f.check()?;
    let dir = tempfile::tempdir_in(f.dir.path()).map_err(|e| e.to_string())?;
    let stdin = dir.path().join("stdin");
    let stdout = dir.path().join("stdout");
    let stderr = dir.path().join("stderr");
    fs::write(&stdin, INPUT).map_err(|e| e.to_string())?;
    fs::write(&stdout, []).map_err(|e| e.to_string())?;
    fs::write(&stderr, []).map_err(|e| e.to_string())?;
    let mut input = fs::File::open(&stdin).map_err(|e| e.to_string())?;
    let out = fs::OpenOptions::new()
        .write(true)
        .open(&stdout)
        .map_err(|e| e.to_string())?;
    let err = fs::OpenOptions::new()
        .write(true)
        .open(&stderr)
        .map_err(|e| e.to_string())?;
    f.check()?;
    let deadline = Instant::now() + LIMIT;
    let mut child = Command::new("/usr/bin/prlimit")
        .args(["--core=0:0", "--fsize=4096:4096", "--"])
        .arg(&f.path)
        .env_clear()
        .env("PATH", "")
        .current_dir(dir.path())
        .stdin(input.try_clone().map_err(|e| e.to_string())?)
        .stdout(out)
        .stderr(err)
        .spawn()
        .map_err(|e| e.to_string())?;
    let status = loop {
        let intact = file_len(&stdin) == Some(INPUT.len() as u64)
            && file_len(&stdout) == Some(0)
            && file_len(&stderr) == Some(0);
        match child.try_wait() {
            Ok(Some(s)) if intact && Instant::now() < deadline => break s,
            Ok(None) if intact && Instant::now() < deadline => {
                std::thread::sleep(Duration::from_millis(1))
            }
            _ => {
                let _ = child.kill();
                let _ = child.wait();
                return Err("fixed pair child failed or exceeded stdio/time limits".into());
            }
        }
    };
    if file_len(&stdin) != Some(INPUT.len() as u64)
        || file_len(&stdout) != Some(0)
        || file_len(&stderr) != Some(0)
        || input.stream_position().map_err(|e| e.to_string())? != 0
        || fs::read(&stdin).map_err(|e| e.to_string())? != INPUT
        || Instant::now() >= deadline
    {
        return Err("fixed pair child stdio/deadline differs".into());
    }
    status
        .code()
        .and_then(|n| u8::try_from(n).ok())
        .ok_or("fixed pair abnormal exit".into())
}
#[test]
#[ignore = "Controlled fixed native regression; run exact test only after model admission"]
fn private_pair_native_fixed_source_after_same_original_model_gate() {
    let module = source().unwrap();
    let proof = verify_sequence_module(&module).unwrap();
    let graph = prepare_scoped_loan_byte_graph(&proof).unwrap();
    let plan = prepare_scoped_pair_machine_layout(&graph).unwrap();
    let original = Original::new(&plan).unwrap();
    assert_eq!(Ready::new(&original).unwrap().run().unwrap(), NORMAL);
}
#[test]
fn private_pair_native_gate_rejects_changed_original_without_launch() {
    let module = source().unwrap();
    let proof = verify_sequence_module(&module).unwrap();
    let graph = prepare_scoped_loan_byte_graph(&proof).unwrap();
    let plan = prepare_scoped_pair_machine_layout(&graph).unwrap();
    let original = Original::new(&plan).unwrap();
    assert!(Ready::new(&original).is_ok());
    let other =
        owned::lower_module(&rable_syntax::parse(&SOURCE.replace("321", "322")).unwrap()).unwrap();
    let other_proof = verify_sequence_module(&other).unwrap();
    let other_graph = prepare_scoped_loan_byte_graph(&other_proof).unwrap();
    let other_plan = prepare_scoped_pair_machine_layout(&other_graph).unwrap();
    assert!(Original::new(&other_plan).is_err());
    fs::set_permissions(&original.path, fs::Permissions::from_mode(0o600)).unwrap();
    let mut changed = original.bytes.clone();
    changed[0] ^= 1;
    fs::write(&original.path, &changed).unwrap();
    fs::set_permissions(&original.path, fs::Permissions::from_mode(0o500)).unwrap();
    assert!(Ready::new(&original).is_err());
    fs::set_permissions(&original.path, fs::Permissions::from_mode(0o600)).unwrap();
    fs::write(&original.path, &original.bytes).unwrap();
    fs::set_permissions(&original.path, fs::Permissions::from_mode(0o500)).unwrap();
    assert!(original.check().is_ok());
    fs::set_permissions(&original.path, fs::Permissions::from_mode(0o400)).unwrap();
    assert!(Ready::new(&original).is_err());
    fs::set_permissions(&original.path, fs::Permissions::from_mode(0o500)).unwrap();
    let alias = original.dir.path().join("extra-hard-link");
    fs::hard_link(&original.path, &alias).unwrap();
    assert!(Ready::new(&original).is_err());
    fs::remove_file(alias).unwrap();
    let saved = original.dir.path().join("retained-old-inode");
    fs::rename(&original.path, &saved).unwrap();
    symlink(&saved, &original.path).unwrap();
    assert!(Ready::new(&original).is_err());
    fs::remove_file(&original.path).unwrap();
    fs::write(&original.path, &original.bytes).unwrap();
    fs::set_permissions(&original.path, fs::Permissions::from_mode(0o500)).unwrap();
    assert!(Ready::new(&original).is_err());
    // Retain original inode for the lifetime of the negative fixture;
    // a byte-identical new file is not the proven original.
    assert_ne!(
        fs::symlink_metadata(&original.path).unwrap().ino(),
        original.original.metadata().unwrap().ino()
    );
}
