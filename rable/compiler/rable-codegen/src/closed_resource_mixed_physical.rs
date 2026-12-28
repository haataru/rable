//! One exact normal Linux regression for the canonical mixed fixture.
//! The regular gate remains model-only. None of the constructors accept a
//! source string, arbitrary executable path, response schedule, argument, or
//! output destination. The sole physical observation is an ignored test.
use super::*;
use rable_semantics::ResourceFixtureSnapshot;
use std::{
    io::{Seek, Write},
    os::unix::fs::{MetadataExt, OpenOptionsExt, PermissionsExt},
    process::Command,
    time::{Duration, Instant},
};

const EXPECTED: u8 = 73;
const INPUT: &[u8] = b"unused exact canonical mixed resource input";
const LIMIT: Duration = Duration::from_secs(5);
// Recorded SHA-256 of the fixed LF source literal (729 UTF-8 bytes).
// Authorization uses exact source equality and full retained image bytes,
// not either fingerprint. A diagnostic checksum avoids a new hash crate.
const SOURCE_SHA256: &str = "49d474e24b53bc87a9e6f392d6826f8be6df60eb2f2efbd037ce7168e997fbfe";
const SOURCE_BYTES: usize = 729;
const SOURCE_FINGERPRINT: u64 = 0x0ebbf94d8420a31b;

fn fingerprint(bytes: &[u8]) -> u64 {
    bytes.iter().fold(0xcbf29ce484222325, |state, &byte| {
        (state ^ u64::from(byte)).wrapping_mul(0x100000001b3)
    })
}

struct MixedReady<'artifact, 'resource, 'pure, 'source> {
    artifact: &'artifact PreparedCanonicalMixed<'resource, 'pure, 'source>,
    plan: CanonicalMixedResourcePlan,
    image_fingerprint: u64,
}

impl<'artifact, 'resource, 'pure, 'source> MixedReady<'artifact, 'resource, 'pure, 'source> {
    fn new(
        artifact: &'artifact PreparedCanonicalMixed<'resource, 'pure, 'source>,
    ) -> Result<Self, String> {
        artifact.check()?;
        let source = artifact.proof.graph().source();
        if source != MIXED_SOURCE
            || source.len() != SOURCE_BYTES
            || fingerprint(source.as_bytes()) != SOURCE_FINGERPRINT
            || artifact.proof.histories().len() != 3
            || artifact.proof.complete_histories() != 2
            || artifact.proof.shorter_histories() != 1
        {
            return Err("not the exact fixed canonical mixed source and K1 proof".into());
        }

        // All three independently matched histories must come from this same
        // original retained image, including a typed shorter observation
        // with no invented response. The expected physical normal status is
        // fixed independently, not inferred from a decoded terminal code.
        let mut available = false;
        let mut denied = false;
        let mut shorter = false;
        for history in artifact.proof.histories() {
            let actual = artifact.observe(history)?;
            match (history.responses(), actual) {
                ([], CanonicalMixedResourceRun::MissingResponse(actual)) => {
                    if shorter
                        || actual.pure.is_some()
                        || actual.allocations_consumed != 0
                        || !actual.retired.is_empty()
                        || actual.owner != 1
                        || actual.target != 1
                        || artifact.mixed.reserves.as_slice() != [actual.site]
                        || actual.state
                            != [ResourceFixtureSnapshot {
                                id: 1,
                                capacity: 0,
                                bytes: Vec::new(),
                            }]
                        || actual.owners != [(actual.site.owner, 1)]
                    {
                        return Err("fixed canonical mixed shorter history differs".into());
                    }
                    shorter = true;
                }
                ([ReserveResponse::Denied], CanonicalMixedResourceRun::Complete(actual)) => {
                    if denied
                        || actual.pure.is_some()
                        || actual.resource.elf.exit_arg != 0
                        || actual.resource.elf.exit != 0
                        || actual.resource.allocations_consumed != 1
                        || actual.resource.unused_allocations != 0
                        || actual.resource.retired != [1]
                    {
                        return Err("fixed canonical mixed denial history differs".into());
                    }
                    denied = true;
                }
                ([ReserveResponse::Available], CanonicalMixedResourceRun::Complete(actual)) => {
                    let ordinary = actual
                        .pure
                        .ok_or("fixed canonical mixed normal call absent")?;
                    let expected_owner = ResourceFixtureSnapshot {
                        id: 1,
                        capacity: 1,
                        bytes: vec![42],
                    };
                    if available
                        || actual.resource.elf.exit_arg != u64::from(EXPECTED)
                        || actual.resource.elf.exit != EXPECTED
                        || actual.resource.allocations_consumed != 1
                        || actual.resource.unused_allocations != 0
                        || actual.resource.retired != [1]
                        || ordinary.arguments != [1]
                        || ordinary.status != 0
                        || ordinary.result != u64::from(EXPECTED)
                        || ordinary.caller != 1
                        || ordinary.callee_global != 2
                        || ordinary.dest != artifact.mixed.pure.dest
                        || ordinary.offset != artifact.mixed.pure.offset
                        || ordinary.result_store != artifact.mixed.pure.result_store
                        || ordinary.before != [expected_owner]
                        || ordinary.after != ordinary.before
                        || ordinary.owners_before != [(artifact.mixed.reserves[0].owner, 1)]
                        || ordinary.owners_after != ordinary.owners_before
                        || ordinary.nested.len() != 2
                    {
                        return Err("fixed canonical mixed normal history differs".into());
                    }
                    available = true;
                }
                _ => return Err("unexpected fixed canonical mixed history".into()),
            }
        }
        if !(available && denied && shorter) {
            return Err("fixed canonical mixed history coverage incomplete".into());
        }
        artifact.check()?;
        let ready = Self {
            artifact,
            plan: artifact.mixed.clone(),
            image_fingerprint: fingerprint(&artifact.bytes),
        };
        ready.check_mode(0o400)?;
        Ok(ready)
    }

    fn check_mode(&self, mode: u32) -> Result<(), String> {
        if self.artifact.proof.graph().source() != MIXED_SOURCE
            || self.artifact.mixed != self.plan
            || fingerprint(&self.artifact.bytes) != self.image_fingerprint
        {
            return Err(
                "fixed mixed physical marker no longer matches proof/image/metadata".into(),
            );
        }
        self.artifact.check_mode(mode)
    }

    // Consume this exact marker. No other function takes a raw image path
    // and no second launch/retry can be authorized by a consumed marker.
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
                "fixed mixed Linux status {observed}, expected {EXPECTED}"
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
        return Err("fixed mixed child descriptor changed or exceeded its exact bound".into());
    }
    Ok(())
}

// The sole generated process launch in this test child. Current directory,
// file descriptors, path and arguments are fixed compiler-owned resources.
// The bounded observation does not assert an adversarial host sandbox or
// claim physical coverage of allocation denial or the modeled heap trace.
fn run_original(gate: &MixedReady<'_, '_, '_, '_>) -> Result<u8, String> {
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
        return Err("fixed mixed physical deadline expired before child".into());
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
                    "fixed mixed physical child failed or exceeded time/descriptor bounds".into(),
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
        return Err("fixed mixed physical descriptor or scratch observation differs".into());
    }
    gate.check_mode(0o500)?;
    status
        .code()
        .and_then(|code| u8::try_from(code).ok())
        .ok_or_else(|| format!("fixed mixed physical child did not return normally: {status:?}"))
}

#[test]
fn private_canonical_mixed_physical_preflight_without_launch() {
    let graph = rable_mir::canonical_program::lower_source(MIXED_SOURCE).unwrap();
    let pure = rable_logic::canonical_pure::verify_canonical_pure(&graph).unwrap();
    let proof = rable_logic::canonical_resource::verify_canonical_resource(&pure).unwrap();
    let artifact = prepare_mixed(&proof).unwrap();
    let marker = MixedReady::new(&artifact).unwrap();
    marker.check_mode(0o400).unwrap();
    assert_eq!(fingerprint(MIXED_SOURCE.as_bytes()), SOURCE_FINGERPRINT);
}

#[test]
fn private_canonical_mixed_physical_rejects_replaced_changed_wrong_mode_or_link_without_launch() {
    let graph = rable_mir::canonical_program::lower_source(MIXED_SOURCE).unwrap();
    let pure = rable_logic::canonical_pure::verify_canonical_pure(&graph).unwrap();
    let proof = rable_logic::canonical_resource::verify_canonical_resource(&pure).unwrap();
    for change in 0..5 {
        let artifact = prepare_mixed(&proof).unwrap();
        let marker = MixedReady::new(&artifact).unwrap();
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
            MixedReady::new(&artifact).is_err(),
            "changed image admitted {change}"
        );
        // Nothing in these identity-negative cases may launch a child.
    }
}

#[test]
#[ignore = "fixed canonical mixed Linux regression; explicit exact preflight and approval required"]
fn private_canonical_mixed_normal_native_after_exact_gate() {
    let graph = rable_mir::canonical_program::lower_source(MIXED_SOURCE).unwrap();
    let pure = rable_logic::canonical_pure::verify_canonical_pure(&graph).unwrap();
    let proof = rable_logic::canonical_resource::verify_canonical_resource(&pure).unwrap();
    let artifact = prepare_mixed(&proof).unwrap();
    let marker = MixedReady::new(&artifact).unwrap();
    let status = marker.run().unwrap();
    assert_eq!(status, EXPECTED);
    artifact.check().unwrap();
    eprintln!(
        "fixed canonical mixed source SHA-256 {SOURCE_SHA256}, physical status {status}, original restored read-only; exact K1 source/model histories precede one normal run (no physical allocation denial or heap trace)"
    );
}
