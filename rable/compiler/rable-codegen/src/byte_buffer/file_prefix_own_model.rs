//! Same-original bounded FilePrefix model gate for the own O0 caller.
//! A normal library feature compiles this module independently of legacy
//! lowering; internal unit tests retain their original namespace. The
//! comparator, corpus, runtime and startup remain authoritative. No
//! host process, native-ready marker or public build route is produced.
use crate::o0::{
    file_prefix_companion::Candidate as CheckedCompanion, file_prefix_reloc::caller_part,
};
#[cfg(feature = "own-o0-prefix-model")]
use crate::{OwnO0Error, o0::file_prefix_reloc::CallerPart};
use crate::{
    buffer_link,
    file_prefix_common::{FUEL, bind_text, capture_text, check, read_image},
    file_prefix_compare as compare, file_prefix_corpus as corpus,
    native_link::link_file_prefix_parts,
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
    os::unix::fs::{MetadataExt, PermissionsExt},
    path::PathBuf,
};

type R<T> = Result<T, String>;
const MODEL_WORK: u64 = 32_000_000;
fn err(why: &str) -> String {
    format!("private own O0 file prefix model: {why}")
}

struct Candidate<'p> {
    proof: &'p VerifiedFilePrefixComposite,
    bytes: Vec<u8>,
    directory: tempfile::TempDir,
    path: PathBuf,
    device: u64,
    inode: u64,
    #[cfg(feature = "own-o0-prefix-model")]
    caller: CallerPart<'p>,
    #[cfg(feature = "own-o0-prefix-model")]
    helper: CheckedCompanion<'p>,
}
impl<'p> Candidate<'p> {
    fn new(proof: &'p VerifiedFilePrefixComposite) -> R<Self> {
        check(proof)?;
        // Missing selected-companion authority stops even before object
        // assembly/linking. The alternative old Cranelift caller/helper
        // pair is never an implicit or explicit fallback.
        let helper = CheckedCompanion::build(proof)?;
        helper.check(proof)?;
        let caller = caller_part(proof)?;
        caller.recheck()?;
        if !std::ptr::eq(caller.proof(), proof) || caller.selected() != helper.selected() {
            return Err(err("own caller and companion proof binding differs"));
        }
        let targets = caller
            .imports()
            .iter()
            .map(|name| (*name).to_owned())
            .collect();
        let captures = capture_text(
            caller.object(),
            &[("rable_main".to_owned(), true)].into(),
            &targets,
        )?;
        let runtime = buffer_link::compile_buffer_runtime_config(false, false, true, true)?;
        let directory = tempfile::tempdir().map_err(|why| why.to_string())?;
        let output = directory.path().join("model-only-own-prefix");
        link_file_prefix_parts(caller.object(), &runtime, helper.object(), &output)?;
        // No physical-execution authority. Original held candidate path
        // must be a read-only non-executable regular file.
        fs::set_permissions(&output, fs::Permissions::from_mode(0o400))
            .map_err(|why| why.to_string())?;
        let path = fs::canonicalize(&output).map_err(|why| why.to_string())?;
        let bytes = read_image(&path)?;
        bind_text(&bytes, &captures)?;
        helper.audit_linked_image(proof, &bytes)?;
        caller.recheck()?;
        let meta = fs::symlink_metadata(&path).map_err(|why| why.to_string())?;
        let result = Self {
            proof,
            bytes,
            directory,
            path,
            device: meta.dev(),
            inode: meta.ino(),
            #[cfg(feature = "own-o0-prefix-model")]
            caller,
            #[cfg(feature = "own-o0-prefix-model")]
            helper,
        };
        result.check_bytes()?;
        Ok(result)
    }
    fn check_bytes(&self) -> R<()> {
        self.check_mode(0o400)
    }
    fn check_mode(&self, mode: u32) -> R<()> {
        let meta = fs::symlink_metadata(&self.path).map_err(|why| why.to_string())?;
        if !meta.is_file()
            || meta.dev() != self.device
            || meta.ino() != self.inode
            || meta.permissions().mode() & 0o7777 != mode
            || fs::canonicalize(&self.path).map_err(|why| why.to_string())? != self.path
            || self.path.parent()
                != Some(
                    fs::canonicalize(self.directory.path())
                        .map_err(|why| why.to_string())?
                        .as_path(),
                )
            || read_image(&self.path)? != self.bytes
        {
            return Err(err(
                "held own image changed or escaped model-only directory",
            ));
        }
        Ok(())
    }
    fn observe(
        &self,
        p: FilePrefixCompositePolicy<'_>,
        fuel: u64,
    ) -> R<ElfFilePrefixCompositeObservation> {
        self.check_bytes()?;
        let n = self.proof.acquisition().plan().limit;
        let k = if n == 0 { 2 } else { 3 };
        if p.max_bytes != n || p.allocations.len() > k {
            return Err("file prefix candidate policy outside exact sealed bounds".into());
        }
        if fuel == 0 || fuel > FUEL {
            return Err(err("model fuel outside existing bound"));
        }
        let observed = model_closed_file_prefix_composite_elf(&self.bytes, fuel, p);
        self.check_bytes()?;
        observed
    }
}
fn reason(report: &Report) -> Option<Reason> {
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
#[derive(Debug, Default)]
struct Accounting {
    complete: usize,
    application: usize,
    transport: usize,
    negative: usize,
    work: u64,
    covered: Vec<(Reason, Option<CloseOutcome>)>,
    exits: BTreeSet<u8>,
}
impl Accounting {
    fn complete(&mut self, candidate: &Candidate<'_>, case: &corpus::Case) -> R<compare::Matched> {
        if self.complete >= corpus::MAX_COMPLETE {
            return Err(err("existing complete corpus budget exceeded"));
        }
        let remaining = MODEL_WORK
            .checked_sub(self.work)
            .ok_or_else(|| err("aggregate model fuel exceeded"))?;
        let fuel = remaining.min(FUEL);
        if fuel == 0 {
            return Err(err("aggregate model fuel exhausted"));
        }
        let reads = case.reads();
        let policy = case.policy(&reads);
        let matched =
            compare::compare_complete(candidate.proof, policy, |p| candidate.observe(p, fuel))
                .map_err(|why| format!("{why}"))?;
        let report = &matched.reference.acquisition;
        let reason = reason(report).ok_or_else(|| err("actual source terminal reason absent"))?;
        let close = report.close.map(|c| match c {
            CloseStatus::Closed => CloseOutcome::Closed,
            CloseStatus::Error => CloseOutcome::Error,
        });
        if (reason, close) != (case.reason, case.close) {
            return Err(err("exact corpus terminal reason differs"));
        }
        let mut rows = candidate
            .proof
            .cases()
            .iter()
            .filter(|row| row.reason == reason && row.close == close);
        let row = rows
            .next()
            .ok_or_else(|| err("sealed symbolic row absent"))?;
        if rows.next().is_some() {
            return Err(err("duplicate exact terminal proof row"));
        }
        match (row.returned, &matched.reference.completion) {
            (
                CompositeReturn::Application {
                    max_used,
                    max_result,
                },
                CompositeCompletion::Application(v),
            ) if report.completion
                == Completion::Ready(
                    matched
                        .reference
                        .helper_input
                        .ok_or_else(|| err("missing exact acquired prefix"))?,
                )
                && matched
                    .reference
                    .helper_input
                    .is_some_and(|p| p.used <= max_used)
                && v.value() <= max_result
                && matched.exit == v.value() =>
            {
                self.application += 1;
            }
            (
                CompositeReturn::Transport { code, result },
                CompositeCompletion::Transport(actual),
            ) if *actual == code
                && matched.exit == result
                && report.completion == Completion::Failed(code as u8) =>
            {
                self.transport += 1;
            }
            _ => return Err(err("original symbolic terminal projection differs")),
        }
        let work = matched.actual.file.elf.instructions;
        if work == 0 || work > fuel {
            return Err(err("actual decoded work exceeds supplied bound"));
        }
        self.work = self
            .work
            .checked_add(work)
            .ok_or_else(|| err("modeled instructions overflow"))?;
        self.complete += 1;
        self.exits.insert(matched.exit);
        if !self.covered.contains(&(reason, close)) {
            self.covered.push((reason, close));
        }
        Ok(matched)
    }
    fn finish(&self, proof: &VerifiedFilePrefixComposite) -> R<()> {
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
            return Err(err("exact original terminal/negative coverage incomplete"));
        }
        Ok(())
    }
}
fn exact_decoder_error(actual: &str, expected: &str) -> bool {
    actual == expected
        || actual
            .strip_prefix(expected)
            .and_then(|s| s.strip_prefix(" at 0x"))
            .and_then(|s| s.strip_suffix(" (Syscall)"))
            .is_some_and(|address| {
                !address.is_empty() && address.bytes().all(|b| b.is_ascii_hexdigit())
            })
}
fn negative(candidate: &Candidate<'_>, kind: corpus::Negative, case: &corpus::Case) -> R<()> {
    use compare::CompareFailure;
    use corpus::Negative as N;
    let reads = case.reads();
    let p = case.policy(&reads);
    let n = candidate.proof.acquisition().plan().limit;
    let mut called = false;
    let result = compare::compare_complete(candidate.proof, p, |_| {
        called = true;
        Err(err("negative reference must not invoke decoder"))
    });
    let correct = match (kind, result) {
        (
            N::MissingAllocation,
            Err(CompareFailure::Incomplete(Incomplete::Buffer(Inconclusive::Reservation))),
        ) => true,
        (N::MissingRead, Err(CompareFailure::Incomplete(Incomplete::MissingReadResponse))) => true,
        (
            N::MalformedEmpty,
            Err(CompareFailure::Policy("supplied data outside bounded profile")),
        ) => true,
        (
            N::MalformedCount,
            Err(CompareFailure::Fault(Fault::MalformedData { requested, actual })),
        ) => requested == n.max(1) && actual == requested + 1,
        (N::ExcessAllocation, Err(CompareFailure::Policy("supplied schedule exceeds bound"))) => {
            true
        }
        (N::WrongBound, Err(CompareFailure::Policy("bound differs from exact candidate"))) => true,
        _ => false,
    };
    if called || !correct {
        return Err(err(
            "exact original negative reference classification differs",
        ));
    }
    let expected = match kind {
        N::MissingAllocation => "resource fixture allocation schedule exhausted (inconclusive)",
        N::MissingRead => "file validator read schedule exhausted (inconclusive)",
        N::MalformedEmpty => "file prefix supplied data outside bounds (inconclusive)",
        N::MalformedCount => "file validator malformed read count (inconclusive)",
        N::ExcessAllocation | N::WrongBound => {
            "file prefix candidate policy outside exact sealed bounds"
        }
    };
    match candidate.observe(p, FUEL) {
        Err(actual) if exact_decoder_error(&actual, expected) => Ok(()),
        Err(actual) => Err(format!("own prefix negative {kind:?} differs: {actual}")),
        Ok(_) => Err(err("negative unexpectedly completed")),
    }
}
/// All original complete/negative and literal scratch-partition model
/// rows against one retained linked image. No runtime source file is
/// created, no process execution, no application publication.
#[cfg(test)]
struct Scratch {
    content: Option<Vec<u8>>,
    expected: u8,
}
struct Preflight {
    accounting: Accounting,
    #[cfg(test)]
    cases: Vec<Scratch>,
}
fn preflight(candidate: &Candidate<'_>) -> R<Preflight> {
    candidate.check_bytes()?;
    let proof = candidate.proof;
    let n = proof.acquisition().plan().limit;
    let mut accounting = Accounting::default();
    for case in corpus::complete(n)? {
        accounting.complete(candidate, &case)?;
    }
    for (kind, case) in corpus::negatives(n)? {
        if accounting.negative >= corpus::MAX_NEGATIVE {
            return Err(err("negative corpus budget exceeded"));
        }
        negative(candidate, kind, &case)?;
        accounting.negative += 1;
    }
    #[cfg(test)]
    let mut cases = Vec::new();
    let mut count = 0;
    for content in corpus::physical(n)? {
        if count >= 6 {
            return Err(err("fixed scratch case count exceeded"));
        }
        let mut expected = None;
        for case in corpus::for_scratch(n, content.as_deref())? {
            let matched = accounting.complete(candidate, &case)?;
            if expected.is_some_and(|previous| previous != matched.exit) {
                return Err(err("scratch partition returned different status"));
            }
            match (&content, &matched.reference.completion) {
                (None, CompositeCompletion::Transport(_)) if matched.exit == 131 => {}
                (Some(bytes), CompositeCompletion::Transport(_))
                    if bytes.len() as u64 == n + 1 && matched.exit == 132 => {}
                (Some(bytes), CompositeCompletion::Application(_))
                    if bytes.len() as u64 <= n && matched.exit <= 127 => {}
                _ => return Err(err("original scratch model result class differs")),
            }
            expected = Some(matched.exit);
        }
        let expected = expected.ok_or_else(|| err("original scratch row absent"))?;
        count += 1;
        #[cfg(not(test))]
        let _ = expected;
        #[cfg(test)]
        cases.push(Scratch { content, expected });
    }
    accounting.finish(proof)?;
    candidate.check_bytes()?;
    if count == 0 {
        return Err(err("fixed scratch corpus absent"));
    }
    Ok(Preflight {
        accounting,
        #[cfg(test)]
        cases,
    })
}
/// Finite report from the same retained own-O0 image and original proof.
/// Neither this report nor a successful check is authority for native execution,
/// compilation publication, or unrestricted source/target equivalence.
#[cfg(feature = "own-o0-prefix-model")]
#[derive(Debug)]
pub struct OwnO0FilePrefixModelReport<'p> {
    proof: &'p VerifiedFilePrefixComposite,
    accounting: Accounting,
    input_exit: u8,
    input_partitions: usize,
}
#[cfg(feature = "own-o0-prefix-model")]
impl OwnO0FilePrefixModelReport<'_> {
    /// Require the very same admitted proof, not another independently
    /// verified value with identical source text.
    pub fn check_binding(&self, proof: &VerifiedFilePrefixComposite) -> R<()> {
        if !std::ptr::eq(self.proof, proof) {
            return Err(err("detached model report proof"));
        }
        self.accounting.finish(proof)
    }
    pub fn complete_cases(&self) -> usize {
        self.accounting.complete
    }
    pub fn application_cases(&self) -> usize {
        self.accounting.application
    }
    pub fn transport_cases(&self) -> usize {
        self.accounting.transport
    }
    pub fn negative_cases(&self) -> usize {
        self.accounting.negative
    }
    pub fn covered_terminals(&self) -> usize {
        self.accounting.covered.len()
    }
    pub fn decoded_instructions(&self) -> u64 {
        self.accounting.work
    }
    pub fn observed_statuses(&self) -> &BTreeSet<u8> {
        &self.accounting.exits
    }
    /// Exact result for the supplied simulated input under the bounded
    /// successful-transport partitions (or simulated missing input).
    pub fn input_exit(&self) -> u8 {
        self.input_exit
    }
    pub fn input_partitions(&self) -> usize {
        self.input_partitions
    }
}

/// Shared full model gate: never link, decode or account for a second
/// image to construct the report/artifact. The input is only model data.
#[cfg(feature = "own-o0-prefix-model")]
fn checked_model_candidate<'p>(
    proof: &'p VerifiedFilePrefixComposite,
    input: Option<&[u8]>,
) -> Result<(Candidate<'p>, OwnO0FilePrefixModelReport<'p>), OwnO0Error> {
    let n = check(proof).map_err(OwnO0Error::RouteRejected)?.limit;
    let rows = corpus::for_scratch(n, input).map_err(OwnO0Error::RouteRejected)?;
    let candidate = Candidate::new(proof).map_err(OwnO0Error::RouteRejected)?;
    let mut accounting = preflight(&candidate)
        .map_err(OwnO0Error::ModelRejected)?
        .accounting;
    let mut expected = None;
    for case in &rows {
        let matched = accounting
            .complete(&candidate, case)
            .map_err(OwnO0Error::ModelRejected)?;
        if expected.is_some_and(|prior| prior != matched.exit) {
            return Err(OwnO0Error::ModelRejected(err(
                "supplied input partition status differs",
            )));
        }
        expected = Some(matched.exit);
    }
    candidate
        .check_bytes()
        .map_err(OwnO0Error::BindingRejected)?;
    let result = OwnO0FilePrefixModelReport {
        proof,
        accounting,
        input_exit: expected
            .ok_or_else(|| OwnO0Error::ModelRejected(err("missing supplied input observation")))?,
        input_partitions: rows.len(),
    };
    result
        .check_binding(proof)
        .map_err(OwnO0Error::BindingRejected)?;
    Ok((candidate, result))
}

/// Model-only explicit own backend route. The input is simulated
/// `input.txt` contents (None means missing), never a filesystem path.
/// Complete original proof rows, negative policies and fixed scratch rows
/// must succeed against the same image before checking the supplied data.
/// The image remains in a private non-executable temporary directory.
#[cfg(feature = "own-o0-prefix-model")]
pub fn verify_experimental_own_file_prefix_model<'p>(
    proof: &'p VerifiedFilePrefixComposite,
    input: Option<&[u8]>,
) -> R<OwnO0FilePrefixModelReport<'p>> {
    // Preserve the existing report-only signature and diagnostic strings.
    checked_model_candidate(proof, input)
        .map(|(_, report)| report)
        .map_err(|why| match why {
            OwnO0Error::RouteRejected(s)
            | OwnO0Error::ModelRejected(s)
            | OwnO0Error::BindingRejected(s) => s,
        })
}

/// Immutable, finite-model-checked linked image. This is data only: it is
/// neither a NativeReady marker nor permission to publish or execute.
/// The actual input is not embedded in code, and the reported observations
/// do not claim equivalence for all possible byte values or I/O schedules.
#[cfg(feature = "own-o0-prefix-model")]
pub struct OwnO0FilePrefixLinkedArtifact<'p> {
    report: OwnO0FilePrefixModelReport<'p>,
    caller: CallerPart<'p>,
    helper: CheckedCompanion<'p>,
    bytes: Box<[u8]>,
    // Exact independent whole-file readback after all model observations.
    // Keep a bounded byte-for-byte seal, not a collision-prone fingerprint.
    readback: Box<[u8]>,
}
#[cfg(feature = "own-o0-prefix-model")]
impl std::fmt::Debug for OwnO0FilePrefixLinkedArtifact<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("OwnO0FilePrefixLinkedArtifact")
            .field("byte_len", &self.bytes.len())
            .field("complete_cases", &self.report.complete_cases())
            .field("input_exit", &self.report.input_exit())
            .finish_non_exhaustive()
    }
}
#[cfg(feature = "own-o0-prefix-model")]
impl<'p> OwnO0FilePrefixLinkedArtifact<'p> {
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }
    pub fn report(&self) -> &OwnO0FilePrefixModelReport<'p> {
        &self.report
    }
    /// Recheck the retained source-bound caller, companion and exact linked
    /// image. No filesystem path, runtime input or detached proof is accepted.
    pub fn check_binding(&self, proof: &VerifiedFilePrefixComposite) -> Result<(), OwnO0Error> {
        let check = || -> R<()> {
            self.report.check_binding(proof)?;
            if self.bytes != self.readback
                || !std::ptr::eq(self.caller.proof(), proof)
                || self.caller.selected() != self.helper.selected()
            {
                return Err(err(
                    "retained whole image or original object binding differs",
                ));
            }
            self.caller.recheck()?;
            let targets = self
                .caller
                .imports()
                .iter()
                .map(|name| (*name).to_owned())
                .collect();
            let captures = capture_text(
                self.caller.object(),
                &[("rable_main".to_owned(), true)].into(),
                &targets,
            )?;
            bind_text(&self.bytes, &captures)?;
            self.helper.audit_linked_image(proof, &self.bytes)?;
            Ok(())
        };
        check().map_err(OwnO0Error::BindingRejected)
    }
}

/// Produce the same linked image validated by the complete original model
/// gate, all negative rows and the supplied simulated input partitions.
/// The existing fixed runtime and startup linker are used, not Cranelift
/// caller/helper generation. No fallback or public output path is offered.
#[cfg(feature = "own-o0-prefix-model")]
pub fn compile_experimental_own_file_prefix_linked<'p>(
    proof: &'p VerifiedFilePrefixComposite,
    input: Option<&[u8]>,
) -> Result<OwnO0FilePrefixLinkedArtifact<'p>, OwnO0Error> {
    let (candidate, report) = checked_model_candidate(proof, input)?;
    // Compare the final original 0400 image independently, then consume
    // the private temporary directory. Never return a path or a handle that
    // could be converted into a NativeReady marker.
    candidate
        .check_bytes()
        .map_err(OwnO0Error::BindingRejected)?;
    let readback = read_image(&candidate.path).map_err(OwnO0Error::BindingRejected)?;
    candidate
        .check_bytes()
        .map_err(OwnO0Error::BindingRejected)?;
    if readback != candidate.bytes {
        return Err(OwnO0Error::BindingRejected(err(
            "final whole image readback differs",
        )));
    }
    let Candidate {
        caller,
        helper,
        bytes,
        directory,
        ..
    } = candidate;
    directory
        .close()
        .map_err(|why| OwnO0Error::BindingRejected(format!("own prefix private cleanup: {why}")))?;
    let artifact = OwnO0FilePrefixLinkedArtifact {
        report,
        caller,
        helper,
        bytes: bytes.into_boxed_slice(),
        readback: readback.into_boxed_slice(),
    };
    artifact.check_binding(proof)?;
    Ok(artifact)
}

#[cfg(test)]
fn verify(proof: &VerifiedFilePrefixComposite) -> R<Accounting> {
    let candidate = Candidate::new(proof)?;
    let report = preflight(&candidate)?;
    Ok(report.accounting)
}

#[cfg(test)]
#[path = "file_prefix_own_smoke.rs"]
mod smoke;
#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::file_prefix_composite::verify_file_prefix_composite;
    use rable_mir::file_prefix_composite::check_file_prefix_composite_source;
    #[test]
    fn exact_original_same_image_all_complete_negative_and_scratch_rows() {
        let a = include_str!(
            "../../../rable-mir/tests/fixtures/file-prefix/acquire-prefix-draft.rb.txt"
        );
        let b = include_str!(
            "../../../rable-mir/tests/fixtures/file-prefix/composite-entry-draft.rb.txt"
        );
        for n in [0, 1, 16] {
            let source = format!("{a}\n{b}")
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
            let original =
                check_file_prefix_composite_source(&rable_syntax::parse(&source).unwrap()).unwrap();
            let proof = verify_file_prefix_composite(&original).unwrap();
            let r = verify(&proof).unwrap();
            assert!(r.application > 0 && r.transport > 0);
            assert_eq!(r.complete, r.application + r.transport);
            assert_eq!(r.covered.len(), if n == 0 { 10 } else { 16 });
            assert_eq!(r.negative, 7);
            assert!(r.work > 0 && r.work <= MODEL_WORK);
            assert!(!r.exits.is_empty());
        }
        assert!(exact_decoder_error("read at 0x1234 (Syscall)", "read"));
        assert!(!exact_decoder_error("fuel exhausted", "read"));
    }
    #[cfg(feature = "own-o0-prefix-model")]
    #[test]
    fn exact_linked_artifact_rejects_internal_changed_bytes_even_with_same_report() {
        let a = include_str!(
            "../../../rable-mir/tests/fixtures/file-prefix/acquire-prefix-draft.rb.txt"
        );
        let b = include_str!(
            "../../../rable-mir/tests/fixtures/file-prefix/composite-entry-draft.rb.txt"
        );
        let original =
            check_file_prefix_composite_source(&rable_syntax::parse(&format!("{a}\n{b}")).unwrap())
                .unwrap();
        let proof = verify_file_prefix_composite(&original).unwrap();
        let mut artifact =
            compile_experimental_own_file_prefix_linked(&proof, Some(b"AB")).unwrap();
        assert!(artifact.check_binding(&proof).is_ok());
        let last = artifact.bytes.len() - 1;
        artifact.bytes[last] ^= 1;
        assert!(matches!(
            artifact.check_binding(&proof),
            Err(OwnO0Error::BindingRejected(_))
        ));
        artifact.bytes[last] ^= 1;
        assert!(artifact.check_binding(&proof).is_ok());
        // Even a coordinated byte/readback substitution cannot alter the
        // admitted linked caller text and survive independent object audit.
        use object_reader::{Object, ObjectSection, ObjectSymbol, read::elf::ElfFile64};
        let elf = ElfFile64::<object_reader::Endianness>::parse(artifact.bytes()).unwrap();
        let main = elf
            .symbols()
            .find(|f| f.name() == Ok("rable_main"))
            .unwrap();
        let section = elf.section_by_index(main.section_index().unwrap()).unwrap();
        let at =
            usize::try_from(section.file_range().unwrap().0 + main.address() - section.address())
                .unwrap();
        artifact.bytes[at] ^= 1;
        artifact.readback[at] ^= 1;
        assert!(matches!(
            artifact.check_binding(&proof),
            Err(OwnO0Error::BindingRejected(_))
        ));
    }
}
