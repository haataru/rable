//! One explicitly ignored fixed ordinary Linux smoke, on the same retained
//! own-O0 image after its complete original model/corpus preflight. No
//! caller-provided paths, launch parameters or publication capability.
use super::{
    Candidate, Observation, OwnO0FilePrefixRuntimeCorrespondence, Phase, Preflight, R, Scratch,
    check, corpus, err, observe_bytes, preflight, preflight_observed,
};
use rable_logic::file_prefix_composite::{
    VerifiedFilePrefixComposite, verify_file_prefix_composite,
};
use rable_mir::file_prefix_composite::check_file_prefix_composite_source;
use std::{
    fs,
    io::{Read, Seek, Write},
    os::unix::fs::{MetadataExt, PermissionsExt},
    path::Path,
    process::Command,
    time::{Duration, Instant},
};
const PER_CHILD: Duration = Duration::from_secs(5);
const TOTAL_CHILD: Duration = Duration::from_secs(20);
const INPUT_SENTINEL: &[u8] = b"unused checked file prefix build stdin";

const BOUNDS: [u64; 3] = [0, 1, 16];
const PATTERN: &[u8; 16] = &[
    b'1', 0, 0x80, 0xff, b'X', b'Y', b'Z', 0, b'9', 0xff, 0x80, 0, b'A', b'B', b'C', 10,
];

fn fixed_source(n: u64) -> R<String> {
    if !BOUNDS.contains(&n) {
        return Err(err("unsupported fixed Prefix smoke bound"));
    }
    let a =
        include_str!("../../../rable-mir/tests/fixtures/file-prefix/acquire-prefix-draft.rb.txt");
    let b =
        include_str!("../../../rable-mir/tests/fixtures/file-prefix/composite-entry-draft.rb.txt");
    Ok(format!("{a}\n{b}")
        .replace("\r\n", "\n")
        .replace(
            "vec_try_reserve(&mut main_bytes, 16)",
            &format!("vec_try_reserve(&mut main_bytes, {n})"),
        )
        .replace("total < 16", &format!("total < {n}"))
        .replace("total <= 16", &format!("total <= {n}"))
        .replace(
            "proof_cap(&main_bytes) == 16",
            &format!("proof_cap(&main_bytes) == {n}"),
        )
        .replace("16 - total", &format!("{n} - total"))
        .replace("total == 16", &format!("total == {n}")))
}

fn fixed_proof(n: u64) -> R<VerifiedFilePrefixComposite> {
    let source = fixed_source(n)?;
    let ast = rable_syntax::parse(&source).map_err(|why| format!("{why:?}"))?;
    let original = check_file_prefix_composite_source(&ast).map_err(|why| format!("{why:?}"))?;
    verify_file_prefix_composite(&original).map_err(|why| format!("{why:?}"))
}

fn exact_fixed_proof(proof: &VerifiedFilePrefixComposite) -> R<u64> {
    let n = check(proof)?.limit;
    let source = fixed_source(n)?;
    let ast = rable_syntax::parse(&source).map_err(|why| format!("{why:?}"))?;
    let original = check_file_prefix_composite_source(&ast).map_err(|why| format!("{why:?}"))?;
    if proof.source() != &original {
        return Err(err("physical Prefix requires exact original benign source"));
    }
    Ok(n)
}

// Independent literal original contents, statuses and partition counts.
// No caller-controlled source, policy, input or path reaches the smoke.
fn fixed_cases(n: u64) -> R<Vec<(Scratch, usize)>> {
    let mut over = PATTERN[..n.min(16) as usize].to_vec();
    over.push(b'x');
    let missing = (
        Scratch {
            content: None,
            expected: 131,
        },
        1,
    );
    let case = |bytes: Vec<u8>, expected, partitions| {
        (
            Scratch {
                content: Some(bytes),
                expected,
            },
            partitions,
        )
    };
    match n {
        0 => Ok(vec![missing, case(vec![], 0, 1), case(over, 132, 1)]),
        1 => Ok(vec![
            missing,
            case(vec![], 0, 1),
            case(vec![0], 1, 1),
            case(vec![b'1'], 3, 1),
            case(over, 132, 1),
        ]),
        16 => Ok(vec![
            missing,
            case(vec![], 0, 1),
            case(vec![0; 16], 1, 2),
            case(PATTERN.to_vec(), 2, 2),
            case(PATTERN[..15].to_vec(), 3, 2),
            case(over, 132, 2),
        ]),
        _ => Err(err("unsupported exact fixed Prefix scratch corpus")),
    }
}

fn check_literal_inventory(proof: &VerifiedFilePrefixComposite, report: &Preflight) -> R<()> {
    let n = exact_fixed_proof(proof)?;
    let expected = fixed_cases(n)?;
    let complete = match n {
        0 => 31,
        1 => 41,
        16 => 82,
        _ => unreachable!(),
    };
    let covered = if n == 0 { 10 } else { 16 };
    report.accounting.finish(proof)?;
    if report.accounting.complete != complete
        || report.accounting.negative != 7
        || report.accounting.covered.len() != covered
        || !report
            .cases
            .iter()
            .eq(expected.iter().map(|(case, _)| case))
    {
        return Err(err("exact fixed preflight/case inventory differs"));
    }
    let mut inventory = Vec::new();
    for case in corpus::complete(n)? {
        inventory.push((Phase::Complete, case, None));
    }
    for (_, case) in corpus::negatives(n)? {
        inventory.push((Phase::Negative, case, None));
    }
    for (content, (scratch, partitions)) in expected.iter().enumerate() {
        let rows = corpus::for_scratch(n, scratch.content.as_deref())?;
        if rows.len() != *partitions {
            return Err(err("literal fixed scratch partition count differs"));
        }
        for (partition, case) in rows.into_iter().enumerate() {
            inventory.push((
                Phase::Scratch { content, partition },
                case,
                Some(scratch.expected),
            ));
        }
    }
    if report.accounting.inventory.len() != inventory.len() {
        return Err(err("exact fixed ordered inventory extent differs"));
    }
    for (ordinal, (row, (phase, policy, status))) in report
        .accounting
        .inventory
        .iter()
        .zip(&inventory)
        .enumerate()
    {
        if row.ordinal != ordinal || &row.phase != phase || &row.policy != policy {
            return Err(err("exact fixed ordered inventory policy/ordinal differs"));
        }
        match (&row.observation, phase, status) {
            (Observation::Complete(_), Phase::Complete, None)
            | (Observation::Negative(_), Phase::Negative, None) => {}
            (Observation::Complete(actual), Phase::Scratch { .. }, Some(expected))
                if actual.exit == *expected
                    && actual.source_application == (*expected <= 127)
                    && actual.source_status
                        == if *expected <= 127 {
                            *expected
                        } else {
                            *expected - 128
                        }
                    && actual.decoded.file.elf.exit == *expected => {}
            _ => return Err(err("literal fixed partition status/evidence differs")),
        }
    }
    Ok(())
}

struct NativeReady<'a, 'p> {
    candidate: &'a Candidate<'p>,
    preflight: Preflight,
    seal: Box<Preflight>,
    runtime: OwnO0FilePrefixRuntimeCorrespondence,
}
impl<'a, 'p> NativeReady<'a, 'p> {
    fn new(candidate: &'a Candidate<'p>) -> R<Self> {
        exact_fixed_proof(candidate.proof)?;
        let runtime = candidate.bind_runtime()?;
        let preflight = preflight(candidate)?;
        let ready = Self {
            candidate,
            seal: Box::new(preflight.clone()),
            preflight,
            runtime,
        };
        ready.recheck()?;
        Ok(ready)
    }

    fn recheck(&self) -> R<()> {
        self.candidate.check_bytes()?;
        let proof = self.candidate.proof;
        check_literal_inventory(proof, &self.preflight)?;
        if self.preflight != *self.seal || self.candidate.bind_runtime()? != self.runtime {
            return Err(err("fixed Prefix model/runtime seal differs"));
        }
        // Independent, fresh ordered model on the same retained bytes, not a
        // new link or supplied input. Check original runtime correspondence
        // (including exact caller/companion/startup) on both sides.
        let replay = preflight_observed(proof, &mut |policy, fuel| {
            observe_bytes(proof, &self.candidate.bytes, policy, fuel)
        })?;
        self.candidate.check_bytes()?;
        check_literal_inventory(proof, &replay)?;
        if replay != self.preflight || self.candidate.bind_runtime()? != self.runtime {
            return Err(err(
                "fixed Prefix same-image independent preflight replay differs",
            ));
        }
        self.candidate.check_bytes()
    }
}

// One closed three-image gate. No executable mode transition is reachable
// through the fixed smoke until all original sources and every model report
// (including exact literal partitions and seven negatives each) have passed.
struct FixedReadySet<'a, 'p> {
    ready: [NativeReady<'a, 'p>; 3],
}

impl<'a, 'p> FixedReadySet<'a, 'p> {
    fn new(candidates: &'a [Candidate<'p>; 3]) -> R<Self> {
        for (candidate, n) in candidates.iter().zip(BOUNDS) {
            if exact_fixed_proof(candidate.proof)? != n {
                return Err(err("exact three-image fixed Prefix proof order differs"));
            }
            candidate.check_bytes()?;
        }
        Ok(Self {
            ready: [
                NativeReady::new(&candidates[0])?,
                NativeReady::new(&candidates[1])?,
                NativeReady::new(&candidates[2])?,
            ],
        })
    }

    fn recheck(&self) -> R<()> {
        for (ready, n) in self.ready.iter().zip(BOUNDS) {
            if exact_fixed_proof(ready.candidate.proof)? != n {
                return Err(err("fixed Prefix gate proof order differs"));
            }
            ready.recheck()?;
        }
        Ok(())
    }

    fn complete(self) -> R<usize> {
        // Fresh all-three replay precedes the first executable transition.
        self.recheck()?;
        let mut total = 0;
        for (ready, n) in self.ready.iter().zip(BOUNDS) {
            let mode = HeldExecutableMode::new(ready.candidate)?;
            let mut statuses = Vec::new();
            let result = (|| {
                let deadline = Instant::now() + TOTAL_CHILD;
                for c in &ready.preflight.cases {
                    ready.candidate.check_mode(0o500)?;
                    let status = run_original(ready, c, deadline);
                    ready.candidate.check_mode(0o500)?;
                    let status = status?;
                    if status != c.expected {
                        return Err(format!(
                            "own prefix fixed process exit {status}, expected {}",
                            c.expected
                        ));
                    }
                    statuses.push(status);
                    total += 1;
                }
                Ok(())
            })();
            // Always restore through the exact retained FD before propagating
            // any run error; Drop also attempts restoration on unwinding.
            mode.restore()?;
            result?;
            eprintln!("fixed own Prefix bound {n}: exact original scratch statuses {statuses:?}");
        }
        Ok(total)
    }
}

struct HeldExecutableMode<'a, 'p> {
    candidate: &'a Candidate<'p>,
    restored: bool,
}
impl<'a, 'p> HeldExecutableMode<'a, 'p> {
    fn new(candidate: &'a Candidate<'p>) -> R<Self> {
        candidate.check_bytes()?;
        let mode = Self {
            candidate,
            restored: false,
        };
        candidate
            .file
            .set_permissions(fs::Permissions::from_mode(0o500))
            .map_err(|why| why.to_string())?;
        candidate.check_mode(0o500)?;
        Ok(mode)
    }

    fn restore(mut self) -> R<()> {
        self.candidate
            .file
            .set_permissions(fs::Permissions::from_mode(0o400))
            .map_err(|why| why.to_string())?;
        self.candidate.check_bytes()?;
        self.restored = true;
        Ok(())
    }
}
impl Drop for HeldExecutableMode<'_, '_> {
    fn drop(&mut self) {
        if !self.restored {
            let _ = self
                .candidate
                .file
                .set_permissions(fs::Permissions::from_mode(0o400));
        }
    }
}

fn fingerprint(path: &Path) -> Option<(u64, u64, u64)> {
    let m = fs::symlink_metadata(path).ok()?;
    m.is_file().then_some((m.dev(), m.ino(), m.len()))
}
fn absent(path: &Path) -> bool {
    fs::symlink_metadata(path).is_err_and(|e| e.kind() == std::io::ErrorKind::NotFound)
}
fn content_matches(path: &Path, content: &[u8], id: (u64, u64, u64)) -> Result<bool, String> {
    if fingerprint(path) != Some(id) || id.2 != content.len() as u64 {
        return Ok(false);
    }
    let file = fs::File::open(path).map_err(|e| e.to_string())?;
    let mut bytes = Vec::new();
    file.take(content.len() as u64 + 1)
        .read_to_end(&mut bytes)
        .map_err(|e| e.to_string())?;
    Ok(bytes == content && fingerprint(path) == Some(id))
}
fn create_new(path: &Path, content: &[u8]) -> Result<(u64, u64, u64), String> {
    let mut f = fs::OpenOptions::new()
        .create_new(true)
        .write(true)
        .open(path)
        .map_err(|e| e.to_string())?;
    f.write_all(content).map_err(|e| e.to_string())?;
    let m = f.metadata().map_err(|e| e.to_string())?;
    let id = (m.dev(), m.ino(), m.len());
    if !m.is_file() || !content_matches(path, content, id)? {
        return Err("file prefix scratch fixture creation differed".into());
    }
    Ok(id)
}
// Direct child only on this private checked original, with test-owned
// scratch input.txt and empty environment. Ordinary exit/content observation
// is not a physical read partition, resource trace or hostile-code sandbox.
fn run_original(
    gate: &NativeReady<'_, '_>,
    case: &Scratch,
    total_deadline: Instant,
) -> Result<u8, String> {
    let directory = tempfile::Builder::new()
        .permissions(fs::Permissions::from_mode(0o700))
        .tempdir_in(gate.candidate.directory.path())
        .map_err(|e| e.to_string())?;
    let file = directory.path().join("input.txt");
    let stdin_path = directory.path().join("stdin");
    let stdout_path = directory.path().join("stdout");
    let stderr_path = directory.path().join("stderr");
    let file_id = case
        .content
        .as_ref()
        .map(|bytes| create_new(&file, bytes))
        .transpose()?;
    if file_id.is_none() && !absent(&file) {
        return Err("file prefix missing scratch file unexpectedly exists".into());
    }
    let stdin_id = create_new(&stdin_path, INPUT_SENTINEL)?;
    let stdout_id = create_new(&stdout_path, &[])?;
    let stderr_id = create_new(&stderr_path, &[])?;
    let mut stdin = fs::File::open(&stdin_path).map_err(|e| e.to_string())?;
    let stdout = fs::OpenOptions::new()
        .write(true)
        .open(&stdout_path)
        .map_err(|e| e.to_string())?;
    let stderr = fs::OpenOptions::new()
        .write(true)
        .open(&stderr_path)
        .map_err(|e| e.to_string())?;
    let mut cmd = Command::new("/usr/bin/prlimit");
    cmd.args(["--core=0:0", "--"])
        .arg(&gate.candidate.path)
        .env_clear()
        .env("PATH", "")
        .current_dir(directory.path())
        .stdin(stdin.try_clone().map_err(|e| e.to_string())?)
        .stdout(stdout)
        .stderr(stderr);
    let deadline = (Instant::now() + PER_CHILD).min(total_deadline);
    gate.candidate.check_mode(0o500)?;
    if Instant::now() >= deadline {
        return Err("file prefix controlled child deadline before launch".into());
    }
    let mut child = cmd.spawn().map_err(|e| e.to_string())?;
    let status = loop {
        let bounded = fingerprint(&stdout_path) == Some(stdout_id)
            && fingerprint(&stderr_path) == Some(stderr_id)
            && fingerprint(&stdin_path) == Some(stdin_id)
            && match file_id {
                Some(id) => fingerprint(&file) == Some(id),
                None => absent(&file),
            };
        match child.try_wait() {
            Ok(Some(status)) if bounded && Instant::now() < deadline => break status,
            Ok(None) if bounded && Instant::now() < deadline => {
                std::thread::sleep(Duration::from_millis(1))
            }
            _ => {
                let _ = child.kill();
                let _ = child.wait();
                return Err("file prefix controlled child exceeded content or time bounds".into());
            }
        }
    };
    let stable = match (&case.content, file_id) {
        (Some(bytes), Some(id)) => content_matches(&file, bytes, id)?,
        (None, None) => absent(&file),
        _ => false,
    };
    if !stable
        || !content_matches(&stdin_path, INPUT_SENTINEL, stdin_id)?
        || stdin.stream_position().map_err(|e| e.to_string())? != 0
        || fingerprint(&stdout_path) != Some(stdout_id)
        || fingerprint(&stderr_path) != Some(stderr_id)
        || Instant::now() >= deadline
    {
        return Err("file prefix controlled child changed scratch contents/descriptors or exceeded deadline".into());
    }
    status
        .code()
        .and_then(|c| u8::try_from(c).ok())
        .ok_or_else(|| format!("file prefix controlled child did not exit normally: {status:?}"))
}

fn fixed_proofs() -> R<[VerifiedFilePrefixComposite; 3]> {
    Ok([fixed_proof(0)?, fixed_proof(1)?, fixed_proof(16)?])
}

fn fixed_candidates(proofs: &[VerifiedFilePrefixComposite; 3]) -> R<[Candidate<'_>; 3]> {
    Ok([
        Candidate::new(&proofs[0])?,
        Candidate::new(&proofs[1])?,
        Candidate::new(&proofs[2])?,
    ])
}

// This exact test never enters complete(), HeldExecutableMode or run_original.
// It only links, independently models and validates all three private images.
#[test]
fn exact_all_three_fixed_prefix_preflight_runtime_and_literal_partitions_no_launch() {
    let proofs = fixed_proofs().unwrap();
    let mut candidates = fixed_candidates(&proofs).unwrap();
    candidates.swap(0, 1);
    assert!(FixedReadySet::new(&candidates).is_err());
    candidates.swap(0, 1);
    let mut gates = FixedReadySet::new(&candidates).unwrap();
    gates.recheck().unwrap();
    // Reject paired policy/ordinal and literal status/case substitutions even
    // when the private snapshot is changed to agree, before any mode change.
    let gate = &mut gates.ready[1];
    let original = gate.preflight.clone();
    gate.preflight.cases[2].expected = 3;
    gate.seal = Box::new(gate.preflight.clone());
    assert!(gate.recheck().is_err());
    gate.preflight = original.clone();
    gate.preflight.accounting.inventory.swap(0, 1);
    gate.seal = Box::new(gate.preflight.clone());
    assert!(gate.recheck().is_err());
    gate.preflight = original.clone();
    gate.preflight.accounting.inventory[0].policy = original.accounting.inventory[1].policy.clone();
    gate.seal = Box::new(gate.preflight.clone());
    assert!(gate.recheck().is_err());
    gate.preflight = original.clone();
    assert!(gate.preflight.cases.pop().is_some());
    gate.seal = Box::new(gate.preflight.clone());
    assert!(gate.recheck().is_err());
    gate.preflight = original.clone();
    let row = gate
        .preflight
        .accounting
        .inventory
        .iter_mut()
        .find(|row| matches!(row.phase, Phase::Scratch { .. }))
        .unwrap();
    let Observation::Complete(actual) = &mut row.observation else {
        unreachable!()
    };
    actual.decoded.file.elf.instructions += 1;
    gate.seal = Box::new(gate.preflight.clone());
    assert!(gate.recheck().is_err());
    gate.preflight = original;
    gate.seal = Box::new(gate.preflight.clone());
    gate.runtime.relative_text -= 1;
    assert!(gate.recheck().is_err());
    gate.runtime = gate.candidate.bind_runtime().unwrap();
    gate.candidate.check_bytes().unwrap();
    gates.recheck().unwrap();
    drop(gates);
    for candidate in candidates {
        candidate.close().unwrap();
    }
}

#[test]
#[ignore = "explicit fixed ordinary Linux smoke only after exact retained preflight"]
fn fixed_own_file_prefix_linux_normal_smoke() {
    let proofs = fixed_proofs().unwrap();
    let candidates = fixed_candidates(&proofs).unwrap();
    let ready = FixedReadySet::new(&candidates).unwrap();
    assert_eq!(ready.complete().unwrap(), 14);
    for candidate in candidates {
        candidate.close().unwrap();
    }
}
