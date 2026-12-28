//! One exact normal Linux regression for the canonical nested mixed fixture.
//! All seven same-image proof and independently decoded histories precede
//! the single fixed native observation. Nothing takes caller paths, source,
//! arguments, schedules, or publication destinations as execution authority.
use super::*;
use rable_semantics::ResourceFixtureSnapshot;
use std::{
    io::{Seek, Write},
    os::unix::fs::{MetadataExt, OpenOptionsExt, PermissionsExt},
    process::Command,
    time::{Duration, Instant},
};

const EXPECTED: u8 = 73;
const INPUT: &[u8] = b"unused exact canonical nested resource input";
const LIMIT: Duration = Duration::from_secs(5);
// Diagnostic source fingerprint only; exact literal and full retained ELF
// bytes, metadata, proof and all independent histories are the real gates.
const SOURCE_SHA256: &str = "c9fb90111249bc021018ad5a8b86634b0fabb97b7a211e8eeafce49302c887b0";
const SOURCE_BYTES: usize = 1624;
const SOURCE_FINGERPRINT: u64 = 0x218cd5e49cabca53;
fn fingerprint(bytes: &[u8]) -> u64 {
    bytes.iter().fold(0xcbf29ce484222325, |state, &byte| {
        (state ^ u64::from(byte)).wrapping_mul(0x100000001b3)
    })
}

struct NestedReady<'artifact, 'resource, 'pure, 'source> {
    artifact: &'artifact PreparedNestedMixed<'resource, 'pure, 'source>,
    plan: CanonicalNestedResourcePlan,
    image_fingerprint: u64,
}
impl<'artifact, 'resource, 'pure, 'source> NestedReady<'artifact, 'resource, 'pure, 'source> {
    fn new(
        artifact: &'artifact PreparedNestedMixed<'resource, 'pure, 'source>,
    ) -> Result<Self, String> {
        use ReserveResponse::{Available as A, Denied as D};
        artifact.check()?;
        let source = artifact.proof.graph().source();
        if source != NESTED_SOURCE
            || source.len() != SOURCE_BYTES
            || fingerprint(source.as_bytes()) != SOURCE_FINGERPRINT
            || artifact.proof.histories().len() != 7
            || artifact.proof.complete_histories() != 4
            || artifact.proof.shorter_histories() != 3
        {
            return Err("not the exact fixed canonical nested source and K3 proof".into());
        }
        let mut covered = BTreeSet::new();
        for history in artifact.proof.histories() {
            // observe binds pointer-identical retained proof history plus
            // actual ELF, exact call/return/role/heap and allocation ledger.
            let actual = artifact.observe(history)?;
            let ordinal = match (history.responses(), actual) {
                ([], CanonicalNestedResourceRun::MissingResponse(actual)) => {
                    if actual.function != 4
                        || actual.activation != 0
                        || actual.target != 1
                        || actual.allocations_consumed != 0
                        || !actual.pure.is_empty()
                        || !actual.returns.is_empty()
                    {
                        return Err("nested fixed first missing history differs".into());
                    }
                    0
                }
                ([D], CanonicalNestedResourceRun::Complete(actual)) => {
                    if actual.resource.elf.exit_arg != 0
                        || actual.resource.elf.exit != 0
                        || actual.resource.allocations_consumed != 1
                        || actual.resource.unused_allocations != 0
                        || !actual.pure.is_empty()
                        || !actual.returns.is_empty()
                    {
                        return Err("nested fixed first denial differs".into());
                    }
                    1
                }
                ([A], CanonicalNestedResourceRun::MissingResponse(actual)) => {
                    if actual.function != 4
                        || actual.activation != 0
                        || actual.target != 1
                        || actual.allocations_consumed != 1
                        || !actual.pure.is_empty()
                        || !actual.returns.is_empty()
                    {
                        return Err("nested fixed second missing history differs".into());
                    }
                    2
                }
                ([A, D], CanonicalNestedResourceRun::Complete(actual)) => {
                    if actual.resource.elf.exit_arg != 0
                        || actual.resource.elf.exit != 0
                        || actual.resource.allocations_consumed != 2
                        || actual.resource.unused_allocations != 0
                        || !actual.pure.is_empty()
                        || !actual.returns.is_empty()
                    {
                        return Err("nested fixed second denial differs".into());
                    }
                    3
                }
                ([A, A], CanonicalNestedResourceRun::MissingResponse(actual)) => {
                    if actual.function != 1
                        || actual.activation != 1
                        || actual.target != 2
                        || actual.allocations_consumed != 2
                        || actual.pure.len() != 1
                        || !actual.returns.is_empty()
                        || actual.pure[0].call.result != u64::from(EXPECTED)
                    {
                        return Err("nested fixed dynamic missing history differs".into());
                    }
                    4
                }
                ([A, A, response], CanonicalNestedResourceRun::Complete(actual)) => {
                    let available = *response == A;
                    if actual.resource.elf.exit_arg != u64::from(EXPECTED)
                        || actual.resource.elf.exit != EXPECTED
                        || actual.resource.allocations_consumed != 3
                        || actual.resource.unused_allocations != 0
                        || actual.returns.len() != 2
                        || actual.pure.len() != 3
                    {
                        return Err("nested fixed completed history differs".into());
                    }
                    let expected_owner = ResourceFixtureSnapshot {
                        id: 1,
                        capacity: 1,
                        bytes: vec![42],
                    };
                    let expected_peer = ResourceFixtureSnapshot {
                        id: 2,
                        capacity: 1,
                        bytes: vec![11],
                    };
                    let first = &actual.pure[0];
                    if first.call.caller != 1
                        || first.call.callee_global != 0
                        || first.call.arguments != [1]
                        || first.call.result != u64::from(EXPECTED)
                        || first.call.before != [expected_owner, expected_peer.clone()]
                        || actual.pure.iter().any(|p| {
                            p.call.status != 0
                                || p.call.before != p.call.after
                                || p.roles_before != p.roles_after
                                || !p.call.before.contains(&expected_peer)
                        })
                        || actual.pure[1].call.caller != 1
                        || actual.pure[1].call.callee_global != 2
                        || actual.pure[1].call.arguments != [u64::from(available)]
                        || actual.pure[1].call.result != u64::from(!available)
                        || actual.pure[2].call.caller != 4
                        || actual.pure[2].call.callee_global != 0
                        || actual.pure[2].call.arguments != [1]
                        || actual.pure[2].call.result != u64::from(EXPECTED)
                    {
                        return Err("nested fixed actual ordinary call or peer differs".into());
                    }
                    if available { 6 } else { 5 }
                }
                _ => return Err("unexpected nested fixed history".into()),
            };
            if !covered.insert(ordinal) {
                return Err("duplicate nested fixed history".into());
            }
        }
        if covered != (0..7).collect() {
            return Err("nested fixed history coverage incomplete".into());
        }
        artifact.check()?;
        let ready = Self {
            artifact,
            plan: artifact.plan.clone(),
            image_fingerprint: fingerprint(&artifact.bytes),
        };
        ready.check_mode(0o400)?;
        Ok(ready)
    }
    fn check_mode(&self, mode: u32) -> Result<(), String> {
        if self.artifact.proof.graph().source() != NESTED_SOURCE
            || self.artifact.plan != self.plan
            || fingerprint(&self.artifact.bytes) != self.image_fingerprint
        {
            return Err(
                "nested fixed physical marker no longer matches proof/image/metadata".into(),
            );
        }
        self.artifact.check_mode(mode)
    }
    // Consumed only once; descriptor-bound original mode restored even on
    // failed child run. No generic process runner can take a raw input path.
    fn run(self) -> Result<u8, String> {
        self.check_mode(0o400)?;
        self.artifact
            .original
            .change_mode(&self.artifact.bytes, 0o400, 0o500)?;
        let observed = run_original(&self);
        let restored = self
            .artifact
            .original
            .change_mode(&self.artifact.bytes, 0o500, 0o400);
        restored?;
        self.check_mode(0o400)?;
        let observed = observed?;
        if observed != EXPECTED {
            return Err(format!(
                "fixed nested Linux status {observed}, expected {EXPECTED}"
            ));
        }
        Ok(observed)
    }
}
fn new_file(path: &Path) -> Result<fs::File, String> {
    fs::OpenOptions::new()
        .read(true)
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(path)
        .map_err(|why| why.to_string())
}

fn check_file(file: &fs::File, path: &Path, len: u64) -> Result<(), String> {
    let held = file.metadata().map_err(|why| why.to_string())?;
    let named = fs::symlink_metadata(path).map_err(|why| why.to_string())?;
    if !held.is_file()
        || !named.is_file()
        || held.dev() != named.dev()
        || held.ino() != named.ino()
        || held.nlink() != 1
        || named.nlink() != 1
        || held.len() != len
        || named.len() != len
        || fs::canonicalize(path).map_err(|why| why.to_string())? != path
    {
        return Err(
            "fixed nested mixed child descriptor changed or exceeded its exact bound".into(),
        );
    }
    Ok(())
}

// The sole generated process launch in this test child. Current directory,
// file descriptors, path and arguments are fixed compiler-owned resources.
// The bounded observation does not assert an adversarial host sandbox or
// claim physical coverage of allocation denial or the modeled heap trace.
fn run_original(gate: &NestedReady<'_, '_, '_, '_>) -> Result<u8, String> {
    let (image_path, parent) = gate.artifact.original.fixed_test_paths();
    let scratch = tempfile::tempdir_in(parent).map_err(|why| why.to_string())?;
    let directory = fs::canonicalize(scratch.path()).map_err(|why| why.to_string())?;
    let input_path = directory.join("stdin");
    let stdout_path = directory.join("stdout");
    let stderr_path = directory.join("stderr");
    let mut created = new_file(&input_path)?;
    created.write_all(INPUT).map_err(|why| why.to_string())?;
    created.flush().map_err(|why| why.to_string())?;
    drop(created);
    let mut input = fs::File::open(&input_path).map_err(|why| why.to_string())?;
    let stdout = new_file(&stdout_path)?;
    let stderr = new_file(&stderr_path)?;
    let descriptors = || {
        check_file(&input, &input_path, INPUT.len() as u64)?;
        check_file(&stdout, &stdout_path, 0)?;
        check_file(&stderr, &stderr_path, 0)?;
        Ok::<(), String>(())
    };
    descriptors()?;

    let mut command = Command::new("/usr/bin/prlimit");
    command
        .args(["--core=0:0", "--fsize=0:0", "--"])
        .arg(image_path)
        .env_clear()
        .env("PATH", "")
        .current_dir(&directory)
        .stdin(input.try_clone().map_err(|why| why.to_string())?)
        .stdout(stdout.try_clone().map_err(|why| why.to_string())?)
        .stderr(stderr.try_clone().map_err(|why| why.to_string())?);
    let deadline = Instant::now() + LIMIT;
    // Recheck the same held original, executable mode, bytes and exact
    // linked helper/call catalog immediately before the single child.
    gate.check_mode(0o500)?;
    descriptors()?;
    if Instant::now() >= deadline {
        return Err("fixed nested mixed physical deadline expired before child".into());
    }
    let mut child = command.spawn().map_err(|why| why.to_string())?;
    let status = loop {
        let bounded = descriptors().is_ok() && Instant::now() < deadline;
        match child.try_wait() {
            Ok(Some(status)) if bounded => break status,
            Ok(None) if bounded => std::thread::sleep(Duration::from_millis(1)),
            _ => {
                let _ = child.kill();
                let _ = child.wait();
                return Err(
                    "fixed nested mixed physical child failed or exceeded time/descriptor bounds"
                        .into(),
                );
            }
        }
    };
    descriptors()?;
    // These are the only three files allowed in the test scratch directory.
    let entries = fs::read_dir(&directory)
        .map_err(|why| why.to_string())?
        .map(|entry| entry.map(|e| e.file_name()).map_err(|why| why.to_string()))
        .collect::<Result<BTreeSet<_>, _>>()?;
    let expected_entries: BTreeSet<_> = ["stdin", "stdout", "stderr"]
        .map(std::ffi::OsString::from)
        .into();
    if entries != expected_entries
        || input.stream_position().map_err(|why| why.to_string())? != 0
        || fs::read(&input_path).map_err(|why| why.to_string())? != INPUT
        || Instant::now() >= deadline
    {
        return Err("fixed nested mixed physical descriptor or scratch observation differs".into());
    }
    gate.check_mode(0o500)?;
    status
        .code()
        .and_then(|code| u8::try_from(code).ok())
        .ok_or_else(|| {
            format!("fixed nested mixed physical child did not return normally: {status:?}")
        })
}

#[test]
fn private_canonical_nested_mixed_physical_preflight_without_launch() {
    let graph = rable_mir::canonical_program::lower_source(NESTED_SOURCE).unwrap();
    let pure = rable_logic::canonical_pure::verify_canonical_pure(&graph).unwrap();
    let proof = rable_logic::canonical_resource::verify_canonical_resource(&pure).unwrap();
    let artifact = prepare_nested(&proof).unwrap();
    let marker = NestedReady::new(&artifact).unwrap();
    marker.check_mode(0o400).unwrap();
    assert_eq!(fingerprint(NESTED_SOURCE.as_bytes()), SOURCE_FINGERPRINT);
}

#[test]
fn private_canonical_nested_mixed_physical_rejects_replaced_changed_wrong_mode_or_link_without_launch()
 {
    let graph = rable_mir::canonical_program::lower_source(NESTED_SOURCE).unwrap();
    let pure = rable_logic::canonical_pure::verify_canonical_pure(&graph).unwrap();
    let proof = rable_logic::canonical_resource::verify_canonical_resource(&pure).unwrap();
    for change in 0..5 {
        let artifact = prepare_nested(&proof).unwrap();
        let marker = NestedReady::new(&artifact).unwrap();
        let (path, _) = artifact.original.fixed_test_paths();
        match change {
            0 => fs::set_permissions(path, fs::Permissions::from_mode(0o500)).unwrap(),
            1 => {
                let mut changed = artifact.bytes.clone();
                *changed.last_mut().unwrap() ^= 1;
                fs::set_permissions(path, fs::Permissions::from_mode(0o600)).unwrap();
                fs::OpenOptions::new()
                    .write(true)
                    .open(path)
                    .unwrap()
                    .write_all(&changed)
                    .unwrap();
                fs::set_permissions(path, fs::Permissions::from_mode(0o400)).unwrap();
            }
            2 => {
                let held = path.with_extension("held");
                assert_eq!(
                    fs::symlink_metadata(&held).unwrap_err().kind(),
                    std::io::ErrorKind::NotFound
                );
                fs::rename(path, &held).unwrap();
                let mut replacement = new_file(path).unwrap();
                replacement.write_all(&artifact.bytes).unwrap();
                replacement
                    .set_permissions(fs::Permissions::from_mode(0o400))
                    .unwrap();
            }
            3 => fs::hard_link(path, path.with_extension("alias")).unwrap(),
            4 => {
                let held = path.with_extension("held");
                assert_eq!(
                    fs::symlink_metadata(&held).unwrap_err().kind(),
                    std::io::ErrorKind::NotFound
                );
                fs::rename(path, &held).unwrap();
                std::os::unix::fs::symlink(&held, path).unwrap();
            }
            _ => unreachable!(),
        }
        assert!(marker.check_mode(0o400).is_err(), "change {change}");
        assert!(
            NestedReady::new(&artifact).is_err(),
            "changed image admitted {change}"
        );
        // Nothing in these identity-negative cases may launch a child.
    }
}

#[test]
#[ignore = "fixed canonical nested mixed Linux regression; explicit exact preflight and approval required"]
fn private_canonical_nested_mixed_normal_native_after_exact_gate() {
    let graph = rable_mir::canonical_program::lower_source(NESTED_SOURCE).unwrap();
    let pure = rable_logic::canonical_pure::verify_canonical_pure(&graph).unwrap();
    let proof = rable_logic::canonical_resource::verify_canonical_resource(&pure).unwrap();
    let artifact = prepare_nested(&proof).unwrap();
    let marker = NestedReady::new(&artifact).unwrap();
    let status = marker.run().unwrap();
    assert_eq!(status, EXPECTED);
    artifact.check().unwrap();
    eprintln!(
        "fixed canonical nested mixed source SHA-256 {SOURCE_SHA256}, physical status {status}, original restored read-only; exact K3 source/model histories precede one normal run (no physical allocation denial or heap trace)"
    );
}
