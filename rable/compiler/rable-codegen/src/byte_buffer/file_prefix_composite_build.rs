//! Production bounded fixed-path file-prefix build gate. The source proof,
//! exact linked bytes, all representative reference/decoded comparisons,
//! controlled scratch process checks and no-clobber publication are separate
//! stages. This is finite evidence, not an arbitrary-host security guarantee.
use super::link_fixture;
use crate::{
    file_prefix_common::{FUEL, check, read_image},
    file_prefix_compare::{self as compare, CompareFailure, Matched},
    file_prefix_corpus::{self as corpus, Case, Negative},
};
use rable_logic::{
    file_prefix_composite::{CompositeReturn, VerifiedFilePrefixComposite},
    file_prefix_composite_reference::CompositeCompletion,
    file_prefix_rule::{CloseOutcome, Reason},
};
use rable_semantics::{
    ElfFilePrefixCompositeObservation, FilePrefixCompositePolicy,
    byte_vec::Inconclusive,
    file_prefix_reference::{
        CloseStatus, Completion, Fault, Incomplete, OpenOutcome, Region, Report,
    },
    model_closed_file_prefix_composite_elf,
};
use std::{
    collections::BTreeSet,
    fs,
    io::{Read, Seek, Write},
    os::unix::fs::{MetadataExt, PermissionsExt},
    path::{Path, PathBuf},
    process::Command,
    time::{Duration, Instant},
};

// The source proof and model retain their existing budgets. This additional
// aggregate decoded-instruction guard is a build-profile resource limit,
// never a proof discharger. Negative policies have their separate fixed
// count and per-case fuel limit.
const MODEL_WORK: u64 = 32_000_000;
const PER_CHILD: Duration = Duration::from_secs(5);
const TOTAL_CHILD: Duration = Duration::from_secs(20);
const MAX_CHILDREN: usize = 6;
const INPUT_SENTINEL: &[u8] = b"unused checked file prefix build stdin";

/// Finite observed coverage of the exact published image. Model counts are
/// representative complete/negative schedules, not exhaustive byte values.
/// Modeled exit codes are distinct; native exit codes are the ordered
/// actual ordinary scratch-run results. No physical read/owner trace claim.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FilePrefixArtifactReport {
    pub limit: u64,
    pub modeled_complete_cases: usize,
    pub modeled_application_cases: usize,
    pub modeled_transport_cases: usize,
    pub modeled_negative_cases: usize,
    /// Decoded work of complete representative cases only; negative
    /// checks have their separate fixed per-case fuel ceiling.
    pub modeled_instructions: u64,
    pub modeled_exit_codes: Vec<u8>,
    pub native_cases: usize,
    pub native_exit_codes: Vec<u8>,
}

// Fresh private same-parent image, not the model-only 0400 test fixture or
// a user-supplied executable. Only the exact source proof can produce it.
struct Candidate<'p> {
    proof: &'p VerifiedFilePrefixComposite,
    bytes: Vec<u8>,
    directory: tempfile::TempDir,
    path: PathBuf,
    device: u64,
    inode: u64,
}
impl<'p> Candidate<'p> {
    fn new(proof: &'p VerifiedFilePrefixComposite, parent: &Path) -> Result<Self, String> {
        check(proof)?;
        let abi = proof.private_abi()?;
        if abi.limit() != proof.acquisition().plan().limit {
            return Err("file prefix helper domain differs".into());
        }
        let directory = tempfile::tempdir_in(parent).map_err(|e| e.to_string())?;
        let output = directory.path().join("file-prefix-candidate");
        let bytes = link_fixture(proof, &output)?;
        let path = fs::canonicalize(&output).map_err(|e| e.to_string())?;
        fs::set_permissions(&path, fs::Permissions::from_mode(0o500)).map_err(|e| e.to_string())?;
        let meta = fs::symlink_metadata(&path).map_err(|e| e.to_string())?;
        let result = Self {
            proof,
            bytes,
            directory,
            path,
            device: meta.dev(),
            inode: meta.ino(),
        };
        result.check_bytes()?;
        Ok(result)
    }
    fn check_bytes(&self) -> Result<(), String> {
        let meta = fs::symlink_metadata(&self.path).map_err(|e| e.to_string())?;
        if !meta.is_file()
            || meta.dev() != self.device
            || meta.ino() != self.inode
            || meta.permissions().mode() & 0o7777 != 0o500
            || fs::canonicalize(&self.path).map_err(|e| e.to_string())? != self.path
            || self.path.parent()
                != Some(
                    fs::canonicalize(self.directory.path())
                        .map_err(|e| e.to_string())?
                        .as_path(),
                )
            || read_image(&self.path)? != self.bytes
        {
            return Err("file prefix checked candidate changed or escaped its directory".into());
        }
        Ok(())
    }
    fn observe(
        &self,
        p: FilePrefixCompositePolicy<'_>,
        fuel: u64,
    ) -> Result<ElfFilePrefixCompositeObservation, String> {
        self.check_bytes()?;
        let plan = check(self.proof)?;
        let k = if plan.limit == 0 { 2 } else { 3 };
        if p.max_bytes != plan.limit || p.allocations.len() > k {
            return Err("file prefix candidate policy outside exact sealed bounds".into());
        }
        if fuel == 0 || fuel > FUEL {
            return Err("file prefix candidate model fuel outside bound".into());
        }
        let observed = model_closed_file_prefix_composite_elf(&self.bytes, fuel, p);
        self.check_bytes()?;
        observed
    }
}

fn observed_reason(report: &Report) -> Option<Reason> {
    if report.path_reserved == Some(false) {
        return Some(Reason::PathReserveDenied);
    }
    if report.open.as_ref()?.outcome == OpenOutcome::Denied {
        return Some(Reason::OpenDenied);
    }
    if report.main_reserved == Some(false) {
        return Some(Reason::MainReserveDenied);
    }
    if report.probe_reserved == Some(false) {
        return Some(Reason::ProbeReserveDenied);
    }
    let last = report.reads.last()?;
    Some(match (last.region, last.status) {
        (Region::Main, 1) => Reason::MainEof,
        (Region::Main, 2) => Reason::MainError,
        (Region::Probe, 0) => Reason::ProbeData,
        (Region::Probe, 1) => Reason::ProbeEof,
        (Region::Probe, 2) => Reason::ProbeError,
        _ => return None,
    })
}
#[derive(Default)]
struct Accounting {
    complete: usize,
    application: usize,
    transport: usize,
    negative: usize,
    work: u64,
    exits: BTreeSet<u8>,
    covered: Vec<(Reason, Option<CloseOutcome>)>,
}
impl Accounting {
    fn complete(&mut self, candidate: &Candidate<'_>, case: &Case) -> Result<Matched, String> {
        if self.complete >= corpus::MAX_COMPLETE {
            return Err("file prefix complete model case budget exceeded".into());
        }
        let remaining = MODEL_WORK
            .checked_sub(self.work)
            .ok_or("file prefix aggregate model work exceeded")?;
        let fuel = remaining.min(FUEL);
        if fuel == 0 {
            return Err("file prefix aggregate model work exhausted".into());
        }
        let reads = case.reads();
        let policy = case.policy(&reads);
        let matched =
            compare::compare_complete(candidate.proof, policy, |p| candidate.observe(p, fuel))
                .map_err(|e| {
                    format!(
                        "file prefix model case {:?}/{:?}: {e}",
                        case.reason, case.close
                    )
                })?;
        let report = &matched.reference.acquisition;
        let reason =
            observed_reason(report).ok_or("file prefix model case lacks actual terminal reason")?;
        let close = report.close.map(|c| match c {
            CloseStatus::Closed => CloseOutcome::Closed,
            CloseStatus::Error => CloseOutcome::Error,
        });
        if (reason, close) != (case.reason, case.close) {
            return Err("file prefix model case terminal family differed".into());
        }
        let mut rows = candidate
            .proof
            .cases()
            .iter()
            .filter(|row| row.reason == reason && row.close == close);
        let row = rows
            .next()
            .ok_or("file prefix model case not in exact sealed proof")?;
        if rows.next().is_some() {
            return Err("file prefix duplicate sealed symbolic terminal family".into());
        }
        match (row.returned, &matched.reference.completion) {
            (
                CompositeReturn::Application {
                    max_used,
                    max_result,
                },
                CompositeCompletion::Application(value),
            ) if report.completion
                == Completion::Ready(
                    matched
                        .reference
                        .helper_input
                        .ok_or("file prefix application lacks exact acquired input")?,
                )
                && matched
                    .reference
                    .helper_input
                    .is_some_and(|p| p.used <= max_used)
                && value.value() <= max_result
                && matched.exit == value.value() =>
            {
                self.application += 1
            }
            (
                CompositeReturn::Transport { code, result },
                CompositeCompletion::Transport(actual),
            ) if *actual == code
                && matched.exit == result
                && report.completion == Completion::Failed(code as u8) =>
            {
                self.transport += 1
            }
            _ => {
                return Err(
                    "file prefix model result differs from sealed symbolic terminal projection"
                        .into(),
                );
            }
        }
        let instructions = matched.actual.file.elf.instructions;
        if instructions == 0 || instructions > fuel {
            return Err("file prefix observed model work outside supplied budget".into());
        }
        self.work = self
            .work
            .checked_add(instructions)
            .ok_or("file prefix modeled instruction count overflow")?;
        self.complete += 1;
        self.exits.insert(matched.exit);
        if !self.covered.contains(&(reason, close)) {
            self.covered.push((reason, close));
        }
        Ok(matched)
    }
    fn finish_coverage(&self, proof: &VerifiedFilePrefixComposite) -> Result<(), String> {
        if self.complete != self.application + self.transport
            || self.application == 0
            || self.transport == 0
            || self.covered.len() != proof.cases().len()
            || proof
                .cases()
                .iter()
                .any(|row| !self.covered.contains(&(row.reason, row.close)))
            || self.negative != corpus::NEGATIVE_CASES
            || self.negative > corpus::MAX_NEGATIVE
            || self.work > MODEL_WORK
        {
            return Err("file prefix representative gate did not cover exact sealed terminal families and negatives".into());
        }
        Ok(())
    }
}

// Match only the designated deterministic model rejection, optionally with
// the existing decoder's concrete Syscall address suffix. Unknown/fuel,
// text mismatch, unsupported instruction or unrelated errors cannot satisfy
// a negative control.
fn exact_decoder_error(actual: &str, expected: &str) -> bool {
    if actual == expected {
        return true;
    }
    let Some(address) = actual
        .strip_prefix(expected)
        .and_then(|s| s.strip_prefix(" at 0x"))
        .and_then(|s| s.strip_suffix(" (Syscall)"))
    else {
        return false;
    };
    !address.is_empty() && address.bytes().all(|b| b.is_ascii_hexdigit())
}
fn negative(candidate: &Candidate<'_>, kind: Negative, case: &Case) -> Result<(), String> {
    let reads = case.reads();
    let p = case.policy(&reads);
    let n = candidate.proof.acquisition().plan().limit;
    let mut called = false;
    let ref_result = compare::compare_complete(candidate.proof, p, |_| {
        called = true;
        Err("negative reference must not invoke decoder".into())
    });
    let correct = match (kind, ref_result) {
        (
            Negative::MissingAllocation,
            Err(CompareFailure::Incomplete(Incomplete::Buffer(Inconclusive::Reservation))),
        ) => true,
        (
            Negative::MissingRead,
            Err(CompareFailure::Incomplete(Incomplete::MissingReadResponse)),
        ) => true,
        (
            Negative::MalformedEmpty,
            Err(CompareFailure::Policy("supplied data outside bounded profile")),
        ) => true,
        (
            Negative::MalformedCount,
            Err(CompareFailure::Fault(Fault::MalformedData { requested, actual })),
        ) => requested == n.max(1) && actual == requested + 1,
        (
            Negative::ExcessAllocation,
            Err(CompareFailure::Policy("supplied schedule exceeds bound")),
        ) => true,
        (
            Negative::WrongBound,
            Err(CompareFailure::Policy("bound differs from exact candidate")),
        ) => true,
        _ => false,
    };
    if called || !correct {
        return Err(format!(
            "file prefix negative reference classification differs: {kind:?}"
        ));
    }
    // Independently demand rejection for this exact held image too.
    let expected = match kind {
        Negative::MissingAllocation => {
            "resource fixture allocation schedule exhausted (inconclusive)"
        }
        Negative::MissingRead => "file validator read schedule exhausted (inconclusive)",
        Negative::MalformedEmpty => "file prefix supplied data outside bounds (inconclusive)",
        Negative::MalformedCount => "file validator malformed read count (inconclusive)",
        Negative::ExcessAllocation | Negative::WrongBound => {
            "file prefix candidate policy outside exact sealed bounds"
        }
    };
    match candidate.observe(p, FUEL) {
        Err(actual) if exact_decoder_error(&actual, expected) => Ok(()),
        Err(actual) => Err(format!(
            "file prefix negative {kind:?} decoder rejection differs: {actual}"
        )),
        Ok(_) => Err(format!(
            "file prefix negative {kind:?} unexpectedly completed"
        )),
    }
}

struct Scratch {
    content: Option<Vec<u8>>,
    expected: u8,
}
// Unique private marker: all symbolic representative comparisons, exact
// negative controls and literal scratch model rows complete before any
// child. The marker contains no user file path or caller-supplied result.
struct NativeReady<'a, 'p> {
    candidate: &'a Candidate<'p>,
    accounting: Accounting,
    cases: Vec<Scratch>,
}
impl<'a, 'p> NativeReady<'a, 'p> {
    fn new(candidate: &'a Candidate<'p>) -> Result<Self, String> {
        candidate.check_bytes()?;
        let n = candidate.proof.acquisition().plan().limit;
        let mut accounting = Accounting::default();
        for case in corpus::complete(n)? {
            let _ = accounting.complete(candidate, &case)?;
        }
        for (kind, case) in corpus::negatives(n)? {
            if accounting.negative >= corpus::MAX_NEGATIVE {
                return Err("file prefix negative model budget exceeded".into());
            }
            negative(candidate, kind, &case)?;
            accounting.negative += 1;
        }
        let mut cases = Vec::new();
        for content in corpus::physical(n)? {
            if cases.len() >= MAX_CHILDREN {
                return Err("file prefix controlled child budget exceeded".into());
            }
            let mut expected = None;
            for case in corpus::for_scratch(n, content.as_deref())? {
                let matched = accounting.complete(candidate, &case)?;
                if expected.is_some_and(|prev| prev != matched.exit) {
                    return Err(
                        "file prefix scratch reference exit differs across valid partitions".into(),
                    );
                }
                match (&content, &matched.reference.completion) {
                    (None, CompositeCompletion::Transport(_)) if matched.exit == 131 => (),
                    (Some(bytes), CompositeCompletion::Transport(_))
                        if bytes.len() as u64 == n + 1 && matched.exit == 132 => {}
                    (Some(bytes), CompositeCompletion::Application(_))
                        if bytes.len() as u64 <= n && matched.exit <= 127 => {}
                    _ => return Err("file prefix scratch model result class differs".into()),
                }
                expected = Some(matched.exit);
            }
            cases.push(Scratch {
                content,
                expected: expected.ok_or("file prefix scratch case has no exact model match")?,
            });
        }
        accounting.finish_coverage(candidate.proof)?;
        if cases.is_empty() {
            return Err("file prefix controlled native corpus missing".into());
        }
        candidate.check_bytes()?;
        Ok(Self {
            candidate,
            accounting,
            cases,
        })
    }
    fn complete(self) -> Result<FilePrefixArtifactReport, String> {
        let deadline = Instant::now() + TOTAL_CHILD;
        let mut native = Vec::new();
        for case in &self.cases {
            self.candidate.check_bytes()?;
            let actual = run_original(&self, case, deadline);
            self.candidate.check_bytes()?;
            let actual = actual?;
            if actual != case.expected {
                return Err(format!(
                    "file prefix controlled process exit {actual}, expected {}",
                    case.expected
                ));
            }
            native.push(actual);
        }
        Ok(FilePrefixArtifactReport {
            limit: self.candidate.proof.acquisition().plan().limit,
            modeled_complete_cases: self.accounting.complete,
            modeled_application_cases: self.accounting.application,
            modeled_transport_cases: self.accounting.transport,
            modeled_negative_cases: self.accounting.negative,
            modeled_instructions: self.accounting.work,
            modeled_exit_codes: self.accounting.exits.into_iter().collect(),
            native_cases: native.len(),
            native_exit_codes: native,
        })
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
    let directory =
        tempfile::tempdir_in(gate.candidate.directory.path()).map_err(|e| e.to_string())?;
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

/// Build the exact verified standalone bounded read-only File composition
/// for Linux x86-64. The runtime program opens its fixed relative input.txt
/// when launched; the build itself only ever runs against its private
/// generated scratch fixtures. All independent representative model checks
/// and controlled normal exits must agree before the exact original is
/// published atomically without replacing a destination. Trusted source and
/// directory are required; this is not a sandbox or universal refinement.
pub fn build_file_prefix_elf(
    proof: &VerifiedFilePrefixComposite,
    output: &Path,
) -> Result<FilePrefixArtifactReport, String> {
    let name = output
        .file_name()
        .ok_or("file prefix output must name a file")?;
    let parent = output
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let parent = fs::canonicalize(parent).map_err(|e| e.to_string())?;
    let output = parent.join(name);
    match fs::symlink_metadata(&output) {
        Ok(_) => return Err(format!("output already exists: {}", output.display())),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
        Err(e) => return Err(format!("cannot inspect output {}: {e}", output.display())),
    }
    let candidate = Candidate::new(proof, &parent)?;
    let report = NativeReady::new(&candidate)?.complete()?;
    candidate.check_bytes()?;
    fs::hard_link(&candidate.path, &output)
        .map_err(|e| format!("cannot publish {}: {e}", output.display()))?;
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn negative_decoder_does_not_accept_fuel_or_unrelated_error() {
        let expected = "file validator read schedule exhausted (inconclusive)";
        assert!(exact_decoder_error(expected, expected));
        assert!(exact_decoder_error(
            &format!("{expected} at 0x1234 (Syscall)"),
            expected
        ));
        assert!(!exact_decoder_error(
            "model instruction budget exhausted (inconclusive)",
            expected
        ));
        assert!(!exact_decoder_error(
            &format!("{expected} unrelated"),
            expected
        ));
    }
}

#[cfg(test)]
mod production_tests {
    use super::*;
    use rable_logic::file_prefix_composite::verify_file_prefix_composite;
    use rable_mir::file_prefix_composite::check_file_prefix_composite_source;
    const DRIVER: &str =
        include_str!("../../../rable-mir/tests/fixtures/file-prefix/acquire-prefix-draft.rb.txt");
    const ENTRY: &str =
        include_str!("../../../rable-mir/tests/fixtures/file-prefix/composite-entry-draft.rb.txt");
    fn proof(n: u64) -> VerifiedFilePrefixComposite {
        let source = format!("{DRIVER}\n{ENTRY}")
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
            .replace("total == 16", &format!("total == {n}"));
        let parsed = rable_syntax::parse(&source).unwrap();
        verify_file_prefix_composite(&check_file_prefix_composite_source(&parsed).unwrap()).unwrap()
    }
    #[test]
    fn file_prefix_production_existing_and_broken_link_block_before_candidate() {
        let p = proof(16);
        let dir = tempfile::tempdir().unwrap();
        let exists = dir.path().join("already");
        fs::write(&exists, b"preserve").unwrap();
        assert!(
            build_file_prefix_elf(&p, &exists)
                .unwrap_err()
                .contains("output already exists")
        );
        assert_eq!(fs::read(&exists).unwrap(), b"preserve");
        let broken = dir.path().join("broken");
        std::os::unix::fs::symlink(dir.path().join("absent"), &broken).unwrap();
        assert!(
            build_file_prefix_elf(&p, &broken)
                .unwrap_err()
                .contains("output already exists")
        );
        assert!(
            fs::symlink_metadata(&broken)
                .unwrap()
                .file_type()
                .is_symlink()
        );
        assert!(!dir.path().join("absent").exists());
    }
    #[test]
    fn file_prefix_production_changed_image_cannot_construct_marker() {
        let p = proof(16);
        let dir = tempfile::tempdir().unwrap();
        let mut candidate = Candidate::new(&p, dir.path()).unwrap();
        candidate.bytes.push(0);
        assert!(NativeReady::new(&candidate).is_err());
    }
    #[test]
    fn file_prefix_temperature_packet_source_proof_and_model_gate() {
        let source = include_str!("../../../../examples/file-temperature-packet/main.rb");
        let parsed = rable_syntax::parse(source).unwrap();
        let checked = check_file_prefix_composite_source(&parsed).unwrap();
        let proof = verify_file_prefix_composite(&checked).unwrap();
        let continuation = proof.continuation();
        eprintln!("ordinary proof findings: {}", continuation.findings().len());
        let readings = [-32768_i16, -1, 0, 19, 20, 21, 79, 80, 81, 32767];
        for first in readings {
            for second in readings {
                let expected = if first < 20 && second < 20 {
                    1
                } else if first > 80 && second > 80 {
                    2
                } else {
                    0
                };
                let mut bytes = [0; 8];
                bytes[..2].copy_from_slice(&first.to_le_bytes());
                bytes[2..4].copy_from_slice(&second.to_le_bytes());
                let lo = u64::from_le_bytes(bytes);
                for (lo, hi) in [(lo, 0), (lo | 0xffff_ffff_0000_0000, u64::MAX)] {
                    assert_eq!(
                        continuation.interpret_words(lo, hi, 4).unwrap().value(),
                        expected
                    );
                }
            }
        }
        for used in (0..=16).filter(|used| *used != 4) {
            assert_eq!(
                continuation
                    .interpret_words(u64::MAX, u64::MAX, used)
                    .unwrap()
                    .value(),
                3
            );
        }
        let dir = tempfile::tempdir().unwrap();
        let candidate = Candidate::new(&proof, dir.path()).unwrap();
        // Construct the actual production model marker, deliberately do not
        // call complete(), execute the candidate, or publish its bytes.
        let ready = NativeReady::new(&candidate).unwrap();
        assert_eq!(ready.accounting.negative, corpus::NEGATIVE_CASES);
        assert_eq!(ready.accounting.covered.len(), 16);
        assert_eq!(
            ready
                .cases
                .iter()
                .map(|case| case.expected)
                .collect::<Vec<_>>(),
            [131, 3, 3, 3, 3, 132]
        );
        // Independent packet-specific observations supplement, but never
        // replace or enlarge the production gate corpus. In particular its
        // deterministic representatives need not produce the above alarm.
        let mut packet_cases = 0;
        let compare_packet = |content: Option<&[u8]>, expected| {
            let rows = corpus::for_scratch(16, content).unwrap();
            for row in &rows {
                let reads = row.reads();
                let matched = compare::compare_complete(&proof, row.policy(&reads), |policy| {
                    candidate.observe(policy, FUEL)
                })
                .unwrap();
                assert_eq!(matched.exit, expected);
            }
            rows.len()
        };
        for first in readings {
            for second in readings {
                let [a, b] = first.to_le_bytes();
                let [c, d] = second.to_le_bytes();
                let expected = if first < 20 && second < 20 {
                    1
                } else if first > 80 && second > 80 {
                    2
                } else {
                    0
                };
                packet_cases += compare_packet(Some(&[a, b, c, d]), expected);
            }
        }
        packet_cases += compare_packet(None, 131);
        for len in (0..=17).filter(|len| *len != 4) {
            packet_cases += compare_packet(Some(&[0; 17][..len]), if len > 16 { 132 } else { 3 });
        }
        assert_eq!(packet_cases, 233);
        eprintln!("independent source/decoded packet observations: {packet_cases}");
        eprintln!(
            "model gate: {} complete ({} application, {} transport), {} negative; {} decoded instructions; exits {:?}",
            ready.accounting.complete,
            ready.accounting.application,
            ready.accounting.transport,
            ready.accounting.negative,
            ready.accounting.work,
            ready.accounting.exits
        );
    }

    #[test]
    fn file_prefix_production_model_gate_actual_source_zero_and_full_bounds() {
        // Construct the exact private markers and compare all models and
        // negative controls. Deliberately do not run or publish either image.
        for n in [0, 16] {
            let p = proof(n);
            let dir = tempfile::tempdir().unwrap();
            let candidate = Candidate::new(&p, dir.path()).unwrap();
            let ready = NativeReady::new(&candidate).unwrap();
            assert_eq!(ready.accounting.negative, corpus::NEGATIVE_CASES);
            assert_eq!(ready.accounting.covered.len(), if n == 0 { 10 } else { 16 });
        }
    }
    #[test]
    fn file_prefix_production_build_publishes_actual_zero_and_full_bounds_after_gate() {
        // Actual controlled scratch child validation is performed internally
        // by the production build gate, not by using caller runtime files.
        for (n, expected) in [(0, &[131, 0, 132][..]), (16, &[131, 0, 1, 2, 3, 132][..])] {
            let p = proof(n);
            let dir = tempfile::tempdir().unwrap();
            let output = dir.path().join("prefix-elf");
            let report = build_file_prefix_elf(&p, &output).unwrap();
            assert_eq!(report.limit, n);
            assert_eq!(report.native_exit_codes, expected);
            assert_eq!(report.native_cases, expected.len());
            assert_eq!(
                report.modeled_complete_cases,
                report.modeled_application_cases + report.modeled_transport_cases
            );
            assert_eq!(report.modeled_negative_cases, corpus::NEGATIVE_CASES);
            assert!(report.modeled_instructions > 0 && report.modeled_instructions <= MODEL_WORK);
            assert!(fs::symlink_metadata(&output).unwrap().is_file());
            assert!(!dir.path().join("input.txt").exists());
            let bytes = fs::read(&output).unwrap();
            assert!(build_file_prefix_elf(&p, &output).is_err());
            assert_eq!(fs::read(&output).unwrap(), bytes);
        }
    }
}
