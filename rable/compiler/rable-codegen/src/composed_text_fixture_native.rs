//! Explicit private physical regressions of three exact benign Text sources.
//! The original fresh 0500 image is decoded and independently compared on
//! every bounded schedule BEFORE any normal local child can run. No model-only
//! image promotion, user paths, public publication or physical heap-trace claim.
use super::differential::{
    check_descriptor, compare_decoded, event, exhausted, live, lower, schedules, site,
};
use super::*;
use rable_logic::{
    ComposedByteCompletion, ComposedByteStep, SequenceByteError, SequenceGrowthOutcome,
    SequenceModuleArgument, SequenceModuleEvent, SequenceModuleObservation, SequenceModuleResult,
    SequenceOwnerSnapshot, TextConversionKind as LogicConversion, evaluate_composed_text_graph,
    prepare_composed_byte_graph, prepare_composed_text_graph, prepare_composed_text_machine_layout,
    prepare_native_sequence_layout, verify_sequence_module,
};
use rable_mir::owned_sequence as seq;
use rable_mir::owned_sequence::Value as SourceValue;
use rable_semantics::{
    ResourceFixtureAllocation as A, TextTypedEvent,
    owned_sequence_reference::{
        Event, Incomplete, ModuleArgument, ModuleCompletion, ModuleEvent, ModuleReport,
        ModuleResult, Snapshot, TextConversionKind, run_module,
    },
    resource_reference::ReserveResponse as R,
};
use std::{
    io::Seek,
    os::unix::fs::{MetadataExt, PermissionsExt},
    path::PathBuf,
    process::Command,
    time::{Duration, Instant},
};

type Result<T> = std::result::Result<T, String>;
const INPUT: &[u8] = b"unused private text fixture input";
const CHILD_LIMIT: Duration = Duration::from_secs(5);
const SIMPLE: &str = r#"
#[verified] fn keep(t:String)->String effects [Alloc]
ensures{proof_same_owner(result,old(t))}
ensures{proof_cap(result)==proof_cap(old(t)) && proof_prefix(result)==proof_prefix(old(t))}
{let n:u64=string_byte_len(&t);return t;}
#[verified] fn main()->u8 effects [Alloc] ensures{result==20 || result==42 || result==43}
{
 let mut bytes:Vec<u8>=vec_empty::<u8>();let peer:Vec<u16>=vec_empty::<u16>();
 let ready:bool=vec_try_reserve(&mut bytes,2);
 if ready{}else{vec_drop(bytes);vec_drop(peer);return 20;}
 let a:bool=vec_try_push(&mut bytes,194);let b:bool=vec_try_push(&mut bytes,128);
 match string_try_from_utf8(bytes) {
  Result::<String,Vec<u8>>::Ok(t)=>{
   let returned:String=keep(t);let b:u8=string_byte_at(&returned,1);
   let raw:Vec<u8>=string_into_bytes(returned);vec_drop(raw);vec_drop(peer);return 42;
  },
  Result::<String,Vec<u8>>::Err(v)=>{vec_drop(v);vec_drop(peer);return 43;},
 }
}
"#;
const REPAIR: &str = r#"
#[verified] fn keep(text:String)->String effects [Alloc]
ensures{proof_same_owner(result,old(text))}
ensures{proof_cap(result)==proof_cap(old(text)) && proof_prefix(result)==proof_prefix(old(text))}
{let n:u64=string_byte_len(&text);return text;}
#[verified] fn main()->u8 effects [Alloc] ensures{result==20 || result==21 || result==22 || result==42 || result==43}
{
 let mut bytes:Vec<u8>=vec_empty::<u8>();
 let mut peer:Vec<u16>=vec_empty::<u16>();
 let ready:bool=vec_try_reserve(&mut bytes,4);
 if ready {} else {vec_drop(peer);vec_drop(bytes);return 20;}
 let p:bool=vec_try_reserve(&mut peer,1);
 if p {} else {vec_drop(peer);vec_drop(bytes);return 21;}
 let pushed:bool=vec_try_push(&mut peer,65535);
 if pushed {} else {vec_drop(peer);vec_drop(bytes);return 99;}
 let first:bool=vec_try_push(&mut bytes,226);
 let second:bool=vec_try_push(&mut bytes,130);
 match string_try_from_utf8(bytes) {
  Result::<String,Vec<u8>>::Ok(text)=>{string_drop(text);vec_drop(peer);return 99;},
  Result::<String,Vec<u8>>::Err(raw)=>{
   let mut recovered:Vec<u8>=raw;
   let grown:bool=vec_try_reserve(&mut recovered,5);
   if grown {} else {vec_drop(recovered);vec_drop(peer);return 22;}
   let third:bool=vec_try_push(&mut recovered,172);
   match string_try_from_utf8(recovered) {
    Result::<String,Vec<u8>>::Ok(text)=>{
     let moved:String=text;
     let output:String=keep(moved);
     let n:u64=string_byte_len(&output);
     let selected:u8=string_byte_at(&output,2);
     let restored:Vec<u8>=string_into_bytes(output);
     let saved:u8=vec_at(&restored,0);
     vec_drop(restored);vec_drop(peer);return 42;
    },
    Result::<String,Vec<u8>>::Err(raw)=>{vec_drop(raw);vec_drop(peer);return 43;},
   }
  },
 }
}
"#;
fn proof_owner(s: &Snapshot) -> SequenceOwnerSnapshot {
    SequenceOwnerSnapshot {
        identity: s.id.generation(),
        shape: s.shape,
        flavor: s.flavor,
        capacity: s.capacity,
        prefix: s.initialized.clone(),
    }
}
fn proof_args(a: &[ModuleArgument]) -> Result<Vec<SequenceModuleArgument>> {
    a.iter()
        .map(|a| match a {
            ModuleArgument::Take(s) => Ok(SequenceModuleArgument::Take(proof_owner(s))),
            _ => Err("unexpected proof arg".into()),
        })
        .collect()
}
fn proof_history(source: &ModuleReport) -> Result<SequenceModuleObservation> {
    let ModuleCompletion::Returned(value) = &source.completion else {
        return Err("nonordinary source history".into());
    };
    let mut events = vec![];
    for step in &source.steps {
        let at = site(step.site);
        match &step.event {
            ModuleEvent::Call {
                callee,
                callee_activation,
                arguments,
                dest,
            } => events.push(SequenceModuleEvent::OwnerCall {
                site: at,
                callee: *callee,
                callee_activation: *callee_activation,
                arguments: proof_args(arguments)?,
                dest: *dest,
            }),
            ModuleEvent::Operation(Event::Reserve {
                response: Some(r), ..
            }) => events.push(SequenceModuleEvent::Growth {
                site: at,
                outcome: match r {
                    R::Available => SequenceGrowthOutcome::Available,
                    R::Denied => SequenceGrowthOutcome::Denied,
                },
            }),
            ModuleEvent::Return {
                caller,
                arguments,
                value,
                relation_holds,
            } => {
                if !*relation_holds {
                    return Err("source relation not established".into());
                }
                events.push(SequenceModuleEvent::Return {
                    site: at,
                    caller: caller.map(site),
                    arguments: proof_args(arguments)?,
                    return_value: match value {
                        ModuleResult::Owner(s) => SequenceModuleResult::Owner(proof_owner(s)),
                        ModuleResult::Copy(v) => SequenceModuleResult::Copy {
                            shape: v.shape,
                            value: v.value.clone(),
                        },
                        _ => return Err("unexpected proof return".into()),
                    },
                });
            }
            ModuleEvent::LoanStart { .. } | ModuleEvent::LoanEnd { .. } => {
                return Err("unexpected loan history in composed owner-transfer fixture".into());
            }
            ModuleEvent::Operation(Event::TextConversion {
                source,
                before,
                dest,
                after,
                kind,
            }) => events.push(SequenceModuleEvent::TextConversion {
                site: at,
                source: *source,
                before: proof_owner(before),
                dest: *dest,
                after: proof_owner(after),
                kind: match kind {
                    TextConversionKind::IntoBytes => LogicConversion::IntoBytes,
                    TextConversionKind::Utf8Ok => LogicConversion::Utf8Ok,
                    TextConversionKind::Utf8Err => LogicConversion::Utf8Err,
                },
            }),
            ModuleEvent::Enter { arguments, .. } => {
                let _ = proof_args(arguments)?;
            }
            _ => (),
        }
    }
    Ok(SequenceModuleObservation {
        events,
        return_value: value.clone(),
    })
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ExactFixture {
    Valid,
    Invalid,
    Recovered,
}
type LiteralHistory = (u8, usize, Vec<(&'static [u8], bool)>);
impl ExactFixture {
    fn source(self) -> String {
        match self {
            Self::Valid => SIMPLE.into(),
            Self::Invalid => SIMPLE.replace(
                "vec_try_push(&mut bytes,128)",
                "vec_try_push(&mut bytes,127)",
            ),
            Self::Recovered => REPAIR.into(),
        }
    }
    fn growth(self) -> usize {
        if self == Self::Recovered { 3 } else { 1 }
    }
    fn normal(self) -> u8 {
        if self == Self::Invalid { 43 } else { 42 }
    }
    // None is literal exhaustion and never an ordinary successful history.
    fn literal(self, s: &[A]) -> Result<Option<LiteralHistory>> {
        if s.len() > self.growth() {
            return Err("physical text schedule outside exact bound".into());
        }
        Ok(match (self, s) {
            (_, []) => None,
            (_, [A::Denied, ..]) => Some((20, 1, vec![])),
            (Self::Valid, [A::Available]) => Some((42, 1, vec![(&[194, 128], true)])),
            (Self::Invalid, [A::Available]) => Some((43, 1, vec![(&[194, 127], false)])),
            (Self::Recovered, [A::Available, A::Denied, ..]) => Some((21, 2, vec![])),
            (Self::Recovered, [A::Available, A::Available, A::Denied]) => {
                Some((22, 3, vec![(&[226, 130], false)]))
            }
            (Self::Recovered, [A::Available, A::Available, A::Available]) => {
                Some((42, 3, vec![(&[226, 130], false), (&[226, 130, 172], true)]))
            }
            (Self::Recovered, [A::Available] | [A::Available, A::Available]) => None,
            _ => return Err("unexpected literal schedule".into()),
        })
    }
}
#[derive(Clone, Debug, Eq, PartialEq)]
struct Complete {
    status: u8,
    consumed: usize,
    steps: Vec<ComposedByteStep>,
    proof: SequenceModuleObservation,
}
fn reference_history(
    plan: &PreparedComposedTextMachineLayout<'_>,
    s: &[A],
) -> Result<Option<Complete>> {
    if s.len() > plan.max_growth_responses() || plan.max_growth_responses() > 3 {
        return Err("text reference history outside bound".into());
    }
    let graph = plan.graph();
    let verified = graph.verified_module();
    let module = verified.module();
    let logical = s
        .iter()
        .map(|r| match r {
            A::Available => R::Available,
            A::Denied => R::Denied,
        })
        .collect::<Vec<_>>();
    let source = run_module(module, &logical, seq::MAX_WORK as u64)
        .map_err(|why| format!("text source reference: {why:?}"))?;
    let expected = source
        .steps
        .iter()
        .map(|s| ComposedByteStep {
            site: site(s.site),
            event: event(module, &s.event),
            live: live(module, &s.live),
        })
        .collect::<Vec<_>>();
    let byte = evaluate_composed_text_graph(graph, &logical);
    let unused = s
        .len()
        .checked_sub(source.reserves_consumed)
        .ok_or("text source exceeded schedule")?;
    if expected != byte.steps
        || byte.live != live(module, &source.live)
        || byte.responses_consumed != source.reserves_consumed
        || byte.unused_responses != unused
    {
        return Err("text independent source/byte history mismatch".into());
    }
    match &source.completion {
        ModuleCompletion::Returned(Some(SourceValue::U8(status)))
            if byte.completion == ComposedByteCompletion::Returned(*status)
                && byte.live.is_empty() =>
        {
            let proof = proof_history(&source)?;
            if !verified.observations().contains(&proof) {
                return Err("text source history outside proved rows".into());
            }
            Ok(Some(Complete {
                status: *status,
                consumed: source.reserves_consumed,
                steps: expected,
                proof,
            }))
        }
        ModuleCompletion::Incomplete(Incomplete::MissingReserveResponse)
            if unused == 0
                && matches!(
                    byte.completion,
                    ComposedByteCompletion::Stopped {
                        error: SequenceByteError::MissingResponse,
                        ..
                    }
                ) =>
        {
            Ok(None)
        }
        _ => Err("text nonordinary or mismatched completion".into()),
    }
}
// Callback invoked only after complete source/byte/proof correspondence.
fn compare_case(
    plan: &PreparedComposedTextMachineLayout<'_>,
    desc: &TextTypedFixturePlan,
    s: &[A],
    kind: ExactFixture,
    observe: impl FnOnce(&[A]) -> Result<TextTypedObservation>,
) -> Result<Option<Complete>> {
    check_descriptor(plan, desc)?;
    let (expected, (status, consumed, validations)) =
        match (reference_history(plan, s)?, kind.literal(s)?) {
            (Some(expected), Some(literal)) => (expected, literal),
            (None, None) => return Ok(None),
            _ => return Err("text source/literal completion differs".into()),
        };
    if (expected.status, expected.consumed) != (status, consumed) {
        return Err("text literal status/consumption differs".into());
    }
    let actual = observe(s)?;
    if (
        actual.elf.exit,
        actual.elf.exit_arg,
        actual.allocations_consumed,
        actual.unused_allocations,
    ) != (status, u64::from(status), consumed, s.len() - consumed)
    {
        return Err("decoded text result/literal history differs".into());
    }
    compare_decoded(
        plan.graph().verified_module().module(),
        &expected.steps,
        desc,
        &actual,
    )?;
    let observed = actual
        .events
        .iter()
        .filter_map(|e| {
            if let TextTypedEvent::Utf8(v) = e {
                Some(v)
            } else {
                None
            }
        })
        .collect::<Vec<_>>();
    if observed.len() != validations.len() {
        return Err("text literal validator count differs".into());
    }
    for (v, (bytes, valid)) in observed.iter().zip(validations) {
        if v.result != u8::from(valid)
            || v.before != v.after
            || v.before
                .iter()
                .find(|h| h.id == v.owner_id)
                .map(|h| h.bytes.as_slice())
                != Some(bytes)
        {
            return Err("text literal validator result/prefix differs".into());
        }
    }
    Ok(Some(expected))
}
// Fresh original only; not convertible from prior 0400 evidence.
struct Retained<'p, 'g> {
    kind: ExactFixture,
    plan: &'p PreparedComposedTextMachineLayout<'g>,
    desc: TextTypedFixturePlan,
    bytes: Vec<u8>,
    directory: tempfile::TempDir,
    path: PathBuf,
    // Keep an open read-only descriptor so inode reuse cannot make a replacement
    // look like the originally linked file during a model or child check.
    original: fs::File,
}
impl<'p, 'g> Retained<'p, 'g> {
    fn new(kind: ExactFixture, plan: &'p PreparedComposedTextMachineLayout<'g>) -> Result<Self> {
        let source = seq::lower_module(
            &rable_syntax::parse(&kind.source()).map_err(|e| format!("exact text parse: {e:?}"))?,
        )
        .map_err(|e| format!("exact text lower: {e:?}"))?;
        let verified = plan.graph().verified_module();
        if verified.module() != &source
            || plan.capacity_limit() != CAP
            || plan.max_growth_responses() != kind.growth()
            || prepare_native_sequence_layout(verified).is_ok()
            || prepare_composed_byte_graph(verified).is_ok()
        {
            return Err(
                "physical text gate requires exact verified source and distinct text-only profile"
                    .into(),
            );
        }
        let (object, captured) = object(plan)?;
        let directory = tempfile::tempdir().map_err(|e| e.to_string())?;
        fs::set_permissions(directory.path(), fs::Permissions::from_mode(0o700))
            .map_err(|e| e.to_string())?;
        let path = directory.path().join("private-text-regression");
        let runtime = buffer_link::compile_buffer_runtime(true, false)?;
        link_parts(&object, Some(&runtime), None, &path)?;
        fs::set_permissions(&path, fs::Permissions::from_mode(0o500)).map_err(|e| e.to_string())?;
        let path = fs::canonicalize(path).map_err(|e| e.to_string())?;
        let bytes = read_image(&path)?;
        for c in &captured {
            c.bind(&bytes, plan.entry(), true)?;
        }
        let desc = descriptor_from_capture(plan, captured)?;
        check_descriptor(plan, &desc)?;
        let original = fs::File::open(&path).map_err(|e| e.to_string())?;
        let result = Self {
            kind,
            plan,
            desc,
            bytes,
            directory,
            path,
            original,
        };
        result.check()?;
        Ok(result)
    }
    fn check(&self) -> Result<()> {
        let meta = fs::symlink_metadata(&self.path).map_err(|e| e.to_string())?;
        let retained = self.original.metadata().map_err(|e| e.to_string())?;
        if !meta.is_file()
            || meta.dev() != retained.dev()
            || meta.ino() != retained.ino()
            || meta.nlink() != 1
            || meta.permissions().mode() & 0o7777 != 0o500
        {
            return Err("original text identity or mode differs".into());
        }
        check_image(&self.path, &self.directory, &self.bytes)
    }
    fn observe(&self, s: &[A]) -> Result<TextTypedObservation> {
        if s.len() > self.kind.growth() {
            return Err("physical text observation outside exact bound".into());
        }
        self.check()?;
        let result = model_closed_text_typed_elf(&self.bytes, FUEL, &self.desc, s);
        self.check()?;
        result
    }
    fn check_history(&self, s: &[A]) -> Result<Option<Complete>> {
        let mut called = false;
        let fact = compare_case(self.plan, &self.desc, s, self.kind, |schedule| {
            called = true;
            self.observe(schedule)
        })?;
        if fact.is_none() {
            if called {
                return Err("incomplete text history reached complete callback".into());
            }
            match self.observe(s) {
                Err(e) if exhausted(&e) => (),
                Err(e) => return Err(format!("wrong text exhaustion rejection: {e}")),
                Ok(_) => return Err("incomplete text history returned a model result".into()),
            }
        } else if !called {
            return Err("complete text history missing actual model callback".into());
        }
        Ok(fact)
    }
    fn negative_gate(&self) -> Result<()> {
        let schedule = vec![A::Available; self.kind.growth()];
        let mut changed = self.desc.clone();
        let frame = changed
            .frames
            .iter_mut()
            .find(|f| !f.utf8_calls.is_empty())
            .ok_or("text validator frame absent")?;
        frame.markers.retain(|m| m.phase != TextTypedPhase::Utf8Err);
        if check_descriptor(self.plan, &changed).is_ok() {
            return Err("wrong text descriptor accepted".into());
        }
        self.check()?;
        let rejected = model_closed_text_typed_elf(&self.bytes, FUEL, &changed, &schedule);
        self.check()?;
        if rejected.is_ok() {
            return Err("wrong text descriptor passed actual decoder".into());
        }
        let excess = vec![A::Available; self.kind.growth() + 1];
        let mut called = false;
        if compare_case(self.plan, &self.desc, &excess, self.kind, |_| {
            called = true;
            Err("unexpected excess callback".into())
        })
        .is_ok()
            || called
            || self.observe(&excess).is_ok()
        {
            return Err("excess text schedule accepted".into());
        }
        Ok(())
    }
}
struct NativeReady<'a, 'p, 'g> {
    fixture: &'a Retained<'p, 'g>,
}
impl<'a, 'p, 'g> NativeReady<'a, 'p, 'g> {
    fn new(fixture: &'a Retained<'p, 'g>) -> Result<Self> {
        fixture.check()?;
        check_descriptor(fixture.plan, &fixture.desc)?;
        let k = fixture.kind.growth();
        let mut complete = Vec::new();
        let mut covered = Vec::new();
        for schedule in schedules(k) {
            let fact = fixture
                .check_history(&schedule)?
                .ok_or("full text schedule incomplete")?;
            if schedule.iter().all(|a| *a == A::Available) && fact.status != fixture.kind.normal() {
                return Err("exact normal text status mismatch".into());
            }
            if !covered.contains(&fact.proof) {
                covered.push(fact.proof.clone());
            }
            complete.push((schedule, fact));
        }
        let all = fixture.plan.graph().verified_module().observations();
        if complete.len() != 1usize << k
            || covered.len() != all.len()
            || !all.iter().all(|p| covered.contains(p))
        {
            return Err("complete text proof coverage differs".into());
        }
        for len in 0..k {
            for schedule in schedules(len) {
                if let Some(fact) = fixture.check_history(&schedule)?
                    && !complete
                        .iter()
                        .any(|(full, r)| full.starts_with(&schedule) && r == &fact)
                {
                    return Err("short completed text history differs from full prefix".into());
                }
            }
        }
        fixture.negative_gate()?;
        fixture.check()?;
        Ok(Self { fixture })
    }
    fn run(self) -> Result<u8> {
        self.fixture.check()?;
        let result = run_original(&self);
        self.fixture.check()?;
        let actual = result?;
        if actual != self.fixture.kind.normal() {
            return Err(format!("text physical normal exit {actual} differs"));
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
    let mut command = Command::new("/usr/bin/prlimit");
    command
        .args(["--core=0:0", "--fsize=4096:4096", "--"])
        .arg(&f.path)
        .env_clear()
        .env("PATH", "")
        .current_dir(dir.path())
        .stdin(input.try_clone().map_err(|e| e.to_string())?)
        .stdout(output)
        .stderr(err);
    f.check()?;
    let mut child = command.spawn().map_err(|e| e.to_string())?;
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
                return Err("text physical child failed or exceeded time/stdio bounds".into());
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
        return Err("text physical stdio/deadline differs".into());
    }
    status
        .code()
        .and_then(|n| u8::try_from(n).ok())
        .ok_or_else(|| format!("text physical abnormal exit: {status:?}"))
}

fn with_ready(kind: ExactFixture, check: impl FnOnce(NativeReady<'_, '_, '_>)) {
    let module = lower(&kind.source());
    let proof = verify_sequence_module(&module).unwrap();
    let graph = prepare_composed_text_graph(&proof).unwrap();
    let plan = prepare_composed_text_machine_layout(&graph).unwrap();
    let retained = Retained::new(kind, &plan).unwrap();
    let ready = NativeReady::new(&retained).unwrap();
    check(ready);
}
fn run_fixture(kind: ExactFixture) {
    with_ready(kind, |ready| {
        assert_eq!(ready.run().unwrap(), kind.normal())
    });
}
#[test]
fn private_text_all_exact_originals_pass_full_preflight_without_launch() {
    for kind in [
        ExactFixture::Valid,
        ExactFixture::Invalid,
        ExactFixture::Recovered,
    ] {
        with_ready(kind, |ready| ready.fixture.check().unwrap());
    }
}
#[test]
#[ignore = "explicit controlled Linux physical regression; no default launch"]
fn private_text_valid_native_after_exact_model_gate() {
    run_fixture(ExactFixture::Valid);
}
#[test]
#[ignore = "explicit controlled Linux physical regression; no default launch"]
fn private_text_invalid_native_after_exact_model_gate() {
    run_fixture(ExactFixture::Invalid);
}
#[test]
#[ignore = "explicit controlled Linux physical regression; no default launch"]
fn private_text_recovered_native_after_exact_model_gate() {
    run_fixture(ExactFixture::Recovered);
}
#[test]
fn private_text_native_gate_rejects_changed_original_without_launch() {
    use std::io::Write;
    let kind = ExactFixture::Valid;
    let module = lower(&kind.source());
    let proof = verify_sequence_module(&module).unwrap();
    let graph = prepare_composed_text_graph(&proof).unwrap();
    let plan = prepare_composed_text_machine_layout(&graph).unwrap();
    let retained = Retained::new(kind, &plan).unwrap();
    fs::set_permissions(&retained.path, fs::Permissions::from_mode(0o600)).unwrap();
    fs::OpenOptions::new()
        .append(true)
        .open(&retained.path)
        .unwrap()
        .write_all(&[0])
        .unwrap();
    fs::set_permissions(&retained.path, fs::Permissions::from_mode(0o500)).unwrap();
    assert!(NativeReady::new(&retained).is_err());
}
#[test]
fn private_text_native_gate_rejects_byte_identical_replacement_without_launch() {
    let kind = ExactFixture::Valid;
    let module = lower(&kind.source());
    let proof = verify_sequence_module(&module).unwrap();
    let graph = prepare_composed_text_graph(&proof).unwrap();
    let plan = prepare_composed_text_machine_layout(&graph).unwrap();
    let retained = Retained::new(kind, &plan).unwrap();
    // Both paths are internal to this fresh 0700 directory. Keep the original
    // alive while presenting the same path/content/mode with a different inode.
    let moved = retained.directory.path().join("retained-original");
    fs::rename(&retained.path, &moved).unwrap();
    fs::copy(&moved, &retained.path).unwrap();
    assert_eq!(fs::read(&retained.path).unwrap(), retained.bytes);
    assert!(NativeReady::new(&retained).is_err());
}
#[test]
fn private_text_native_gate_rejects_wrong_descriptor_and_incomplete_without_launch() {
    let kind = ExactFixture::Recovered;
    let module = lower(&kind.source());
    let proof = verify_sequence_module(&module).unwrap();
    let graph = prepare_composed_text_graph(&proof).unwrap();
    let plan = prepare_composed_text_machine_layout(&graph).unwrap();
    let retained = Retained::new(kind, &plan).unwrap();
    let mut called = false;
    let incomplete = compare_case(&plan, &retained.desc, &[], kind, |_| {
        called = true;
        Err("unexpected incomplete callback".into())
    })
    .unwrap();
    assert!(incomplete.is_none() && !called);
    retained.negative_gate().unwrap();
    // A descriptor inconsistent with this exact source fails even before a
    // complete callback. No path or execution authority escapes either case.
    let mut retained = retained;
    let mut wrong_catalog = retained.desc.clone();
    wrong_catalog.shapes[0].width += 1;
    assert!(check_descriptor(&plan, &wrong_catalog).is_err());
    retained
        .desc
        .frames
        .iter_mut()
        .find(|f| !f.utf8_calls.is_empty())
        .unwrap()
        .utf8_calls[0]
        .source = u16::MAX;
    assert!(NativeReady::new(&retained).is_err());
}
