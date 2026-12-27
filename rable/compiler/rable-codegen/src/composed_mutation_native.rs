//! Exact fixed benign composed mutation regression. A separately linked
//! private original earns one controlled process observation only after
//! all proof, source, byte, decoded and literal checks succeed.
//! No public path, arbitrary source execution or model-image conversion.
use super::*;
use crate::composed_typed_compare::compare_mixed_all;
use rable_semantics::{
    ResourceFixtureAllocation as A, TypedMutationMarkerOutcome as O, TypedMutationPrimitive as P,
    TypedMutationSite,
};
use std::{
    io::Seek,
    os::unix::fs::PermissionsExt,
    path::Path,
    process::Command,
    time::{Duration, Instant},
};

const NORMAL: u8 = 41;
const INPUT: &[u8] = b"unused private composed mutation fixture input";
const CHILD_LIMIT: Duration = Duration::from_secs(5);

fn proof(source: &str) -> Result<rable_logic::VerifiedSequenceModule, String> {
    let ast = rable_syntax::parse(source).map_err(|e| format!("{e:?}"))?;
    let module = rable_mir::owned_sequence::lower_module(&ast).map_err(|e| format!("{e:?}"))?;
    rable_logic::verify_sequence_module(&module).map_err(|e| format!("{e:?}"))
}
fn exact(plan: &PreparedComposedMutationMachineLayout<'_>) -> Result<(), String> {
    let expected = rable_mir::owned_sequence::lower_module(
        &rable_syntax::parse(SOURCE).map_err(|e| format!("{e:?}"))?,
    )
    .map_err(|e| format!("{e:?}"))?;
    if plan.graph().verified_module().module() != &expected
        || plan.max_growth_responses() != 3
        || plan.capacity_limit() != CAP
    {
        return Err("physical composed mutation requires exact verified fixture".into());
    }
    Ok(())
}
fn fresh<'p, 'g>(
    plan: &'p PreparedComposedMutationMachineLayout<'g>,
) -> Result<Retained<'p, 'g>, String> {
    exact(plan)?;
    Retained::link_original(plan, RetainedMode::FixedPhysical)
}
fn facts(schedule: &[A]) -> Result<(u8, usize), String> {
    match schedule {
        [A::Denied, ..] if schedule.len() <= 3 => Ok((17, 1)),
        [A::Available, A::Denied, ..] if schedule.len() <= 3 => Ok((19, 2)),
        [A::Available, A::Available, _] => Ok((NORMAL, 3)),
        _ => Err("literal composed mutation schedule incomplete or outside bound".into()),
    }
}
fn literal(schedule: &[A], actual: &ComposedMutationObservation) -> Result<(), String> {
    let (status, consumed) = facts(schedule)?;
    if actual.ordinary.elf.exit != status
        || actual.ordinary.elf.exit_arg != u64::from(status)
        || actual.ordinary.allocations_consumed != consumed
        || actual.ordinary.unused_allocations != schedule.len() - consumed
    {
        return Err("literal composed mutation status or allocation history differs".into());
    }
    if status != NORMAL {
        return if actual.mutations.is_empty() {
            Ok(())
        } else {
            Err("mutation ran after acquisition denial".into())
        };
    }
    let [none, replace, pop] = actual.mutations.as_slice() else {
        return Err("literal mutation boundary order differs".into());
    };
    let [old, new] = [[1, 0, 128, 173], [0, 255, 127, 41]];
    let peer_bytes = [1, 0, 128, 42];
    let capacity = if schedule[2] == A::Available { 8 } else { 4 };
    let zero = none
        .primitives
        .first()
        .ok_or("missing literal mutation owner")?;
    let id = zero.owner_id;
    let peer = none
        .owners
        .iter()
        .find(|x| x.id != id)
        .ok_or("literal peer absent")?;
    if peer.activation != 0
        || none.activation != 1
        || replace.activation != 1
        || pop.activation != 0
        || none.site.outcome != O::None
        || replace.site.outcome != O::Some
        || pop.site.outcome != O::Some
    {
        return Err("literal composed mutation frame/branch chronology differs".into());
    }
    use rable_semantics::TypedMutationExitKind as K;
    if !matches!(
        none.site.site,
        TypedMutationSite::Exit {
            kind: K::Replace,
            ..
        }
    ) || !matches!(
        replace.site.site,
        TypedMutationSite::Exit {
            kind: K::Replace,
            ..
        }
    ) || !matches!(pop.site.site, TypedMutationSite::Exit { kind: K::Pop, .. })
    {
        return Err("literal composed mutation kind differs".into());
    }
    let selected = none
        .owners
        .iter()
        .find(|x| x.id == id)
        .ok_or("literal selected owner absent")?;
    if selected.shape == peer.shape
        || selected.stride != 4
        || peer.stride != 4
        || none.primitives.len() != 2
    {
        return Err("literal nominal shape or None primitive family differs".into());
    }
    for (boundary, expected_bytes, expected_old) in [
        (none, old.as_slice(), None),
        (replace, new.as_slice(), Some(old)),
        (pop, &[][..], Some(new)),
    ] {
        let active = boundary
            .owners
            .iter()
            .find(|x| x.id == id)
            .ok_or("literal transferred identity absent")?;
        let storage = boundary
            .live
            .iter()
            .find(|x| x.id == id)
            .ok_or("literal selected storage absent")?;
        let peer_storage = boundary
            .live
            .iter()
            .find(|x| x.id == peer.id)
            .ok_or("literal peer storage absent")?;
        if active.activation != boundary.activation
            || active.function != boundary.function
            || active.shape != selected.shape
            || active.stride != 4
            || !boundary.owners.contains(peer)
            || boundary.owners.len() != 2
            || boundary.live.len() != 2
            || storage.bytes != expected_bytes
            || storage.capacity != capacity
            || peer_storage.bytes != peer_bytes
            || peer_storage.capacity != 4
            || boundary.primitives.iter().any(|p| p.owner_id != id)
        {
            return Err(
                "literal selected identity, capacity or preserved nominal peer differs".into(),
            );
        }
        let supplied = boundary
            .primitives
            .iter()
            .filter(|p| p.site.primitive == P::Read)
            .map(|p| p.result)
            .collect::<Vec<_>>();
        let fresh = boundary
            .copies
            .iter()
            .filter(|c| {
                c.activation == boundary.activation && c.copy.freshly_written.iter().any(|b| *b)
            })
            .collect::<Vec<_>>();
        match expected_old {
            None if supplied.is_empty() && fresh.is_empty() => (),
            Some(v)
                if supplied == v.map(i64::from)
                    && fresh.len() == 1
                    && fresh[0].copy.shape == selected.shape
                    && fresh[0].copy.bytes == v
                    && fresh[0].copy.freshly_written == [true; 4] =>
            {
                ()
            }
            _ => return Err("literal old payload or exact fresh Copy differs".into()),
        }
    }
    Ok(())
}

struct NativeReady<'a, 'p, 'g> {
    fixture: &'a Retained<'p, 'g>,
}
impl<'a, 'p, 'g> NativeReady<'a, 'p, 'g> {
    fn new(fixture: &'a Retained<'p, 'g>) -> Result<Self, String> {
        exact(fixture.plan)?;
        if fixture.mode != RetainedMode::FixedPhysical {
            return Err("physical gate rejects model-only original".into());
        }
        fixture.check_bytes()?;
        let mut count = 0;
        let mut completed = 0;
        let mut short = 0;
        let full = compare_mixed_all(fixture.plan, &fixture.descriptor, |schedule| {
            count += 1;
            let actual = fixture.observe(schedule)?;
            literal(schedule, &actual)?;
            completed += 1;
            short += usize::from(schedule.len() < 3);
            Ok(actual)
        })?;
        let mut masks = BTreeSet::new();
        for row in full {
            if row.schedule.len() != 3
                || (row.status, row.consumed) != facts(&row.schedule)?
                || !masks.insert(
                    row.schedule
                        .iter()
                        .fold(0u8, |mask, a| mask * 2 + u8::from(*a == A::Available)),
                )
            {
                return Err("literal full composed mutation schedule coverage differs".into());
            }
        }
        if (count, completed, short, masks.len()) != (15, 12, 4, 8) {
            return Err(
                "literal composed mutation complete/short/exhausted histories differ".into(),
            );
        }
        // Descriptor and forged observations are both rejected without any
        // physical process. Probe both mutation primitive families.
        let schedule = [A::Available; 3];
        for primitive in [P::Write, P::TruncateTail] {
            let mut changed = fixture.descriptor.clone();
            let site = changed
                .mutations
                .iter_mut()
                .flat_map(|f| &mut f.calls)
                .find(|c| c.primitive == primitive)
                .ok_or("literal mutation primitive absent")?;
            site.ordinal ^= 1;
            let mut called = false;
            if compare_mixed_all(fixture.plan, &changed, |_| {
                called = true;
                Err("mutated descriptor callback".into())
            })
            .is_ok()
                || called
                || fixture.model(&changed, &schedule).is_ok()
            {
                return Err("physical composed mutation descriptor mutation accepted".into());
            }
            if compare_mixed_all(fixture.plan, &fixture.descriptor, |s| {
                let mut x = fixture.observe(s)?;
                if let Some(p) = x
                    .mutations
                    .iter_mut()
                    .flat_map(|b| &mut b.primitives)
                    .find(|p| p.site.primitive == primitive)
                {
                    p.second_argument = Some(999);
                }
                Ok(x)
            })
            .is_ok()
            {
                return Err("physical composed mutation forged argument accepted".into());
            }
        }
        fixture.check_bytes()?;
        Ok(Self { fixture })
    }
    fn run(self) -> Result<u8, String> {
        self.fixture.check_bytes()?;
        let result = run_original(&self);
        self.fixture.check_bytes()?;
        let status = result?;
        if status != NORMAL {
            return Err(format!(
                "physical composed mutation normal status {status}, expected {NORMAL}"
            ));
        }
        Ok(status)
    }
}
fn file_length(path: &Path) -> Option<u64> {
    let m = fs::symlink_metadata(path).ok()?;
    m.is_file().then_some(m.len())
}
// Sole process path, only one fixed, original checked image. Observe the
// normal Linux process result and untouched descriptors, not physical heap
// correspondence or physical allocation-denial histories.
fn run_original(gate: &NativeReady<'_, '_, '_>) -> Result<u8, String> {
    let original = gate.fixture;
    let dir = tempfile::tempdir_in(original.directory.path()).map_err(|e| e.to_string())?;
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
    let intact = || {
        file_length(&stdin) == Some(INPUT.len() as u64)
            && file_length(&stdout) == Some(0)
            && file_length(&stderr) == Some(0)
    };
    original.check_bytes()?;
    let deadline = Instant::now() + CHILD_LIMIT;
    let mut child = Command::new("/usr/bin/prlimit")
        .args(["--core=0:0", "--fsize=4096:4096", "--"])
        .arg(&original.path)
        .env_clear()
        .env("PATH", "")
        .current_dir(dir.path())
        .stdin(input.try_clone().map_err(|e| e.to_string())?)
        .stdout(out)
        .stderr(err)
        .spawn()
        .map_err(|e| e.to_string())?;
    let status = loop {
        match child.try_wait() {
            Ok(Some(s)) if intact() && Instant::now() < deadline => break s,
            Ok(None) if intact() && Instant::now() < deadline => {
                std::thread::sleep(Duration::from_millis(1))
            }
            _ => {
                let _ = child.kill();
                let _ = child.wait();
                return Err(
                    "physical composed mutation child exceeded deadline or descriptor bounds"
                        .into(),
                );
            }
        }
    };
    if !intact()
        || input.stream_position().map_err(|e| e.to_string())? != 0
        || fs::read(&stdin).map_err(|e| e.to_string())? != INPUT
        || Instant::now() >= deadline
    {
        return Err("physical composed mutation descriptor/deadline differs".into());
    }
    status
        .code()
        .and_then(|n| u8::try_from(n).ok())
        .ok_or_else(|| format!("physical composed mutation abnormal result {status:?}"))
}

#[test]
fn private_composed_mutation_physical_model_gate_without_launch() {
    let checked = proof(SOURCE).unwrap();
    let graph = rable_logic::prepare_composed_mutation_graph(&checked).unwrap();
    let plan = rable_logic::prepare_composed_mutation_machine_layout(&graph).unwrap();
    let original = fresh(&plan).unwrap();
    assert!(NativeReady::new(&original).is_ok());
    let model = Retained::new(&plan).unwrap();
    assert!(NativeReady::new(&model).is_err());
    let changed = proof(&SOURCE.replace("code:173", "code:174")).unwrap();
    let changed_graph = rable_logic::prepare_composed_mutation_graph(&changed).unwrap();
    let changed_plan =
        rable_logic::prepare_composed_mutation_machine_layout(&changed_graph).unwrap();
    assert!(fresh(&changed_plan).is_err());
    let replacement = original.directory.path().join("replacement");
    fs::write(&replacement, &original.bytes).unwrap();
    fs::set_permissions(&replacement, fs::Permissions::from_mode(0o500)).unwrap();
    fs::rename(replacement, &original.path).unwrap();
    assert!(NativeReady::new(&original).is_err());

    let original = fresh(&plan).unwrap();
    use std::io::Write;
    fs::set_permissions(&original.path, fs::Permissions::from_mode(0o600)).unwrap();
    fs::OpenOptions::new()
        .append(true)
        .open(&original.path)
        .unwrap()
        .write_all(&[0])
        .unwrap();
    fs::set_permissions(&original.path, fs::Permissions::from_mode(0o500)).unwrap();
    assert!(NativeReady::new(&original).is_err());
}

#[test]
#[ignore = "only exact controlled original under separate approval"]
fn private_composed_mutation_normal_after_exact_model_gate() {
    let checked = proof(SOURCE).unwrap();
    let graph = rable_logic::prepare_composed_mutation_graph(&checked).unwrap();
    let plan = rable_logic::prepare_composed_mutation_machine_layout(&graph).unwrap();
    let original = fresh(&plan).unwrap();
    assert_eq!(NativeReady::new(&original).unwrap().run().unwrap(), NORMAL);
}
