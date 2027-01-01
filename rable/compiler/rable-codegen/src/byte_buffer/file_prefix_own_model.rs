//! Same-original bounded FilePrefix model gate for the own O0 caller.
//! A normal library feature compiles this module independently of legacy
//! lowering; internal unit tests retain their original namespace. The
//! comparator, corpus, runtime and startup remain authoritative. No
//! host process, native-ready marker or public build route is produced.
use crate::o0::{
    file_prefix_companion::Candidate as CheckedCompanion, file_prefix_reloc::caller_part,
};
#[cfg(feature = "own-o0-prefix-model")]
use crate::{
    OwnO0Error,
    o0::{
        file_prefix_reloc::CallerPart,
        implicit_file_runtime_binding::{
            OwnO0FilePrefixRuntimeCorrespondence, bind_prefix_file_runtime,
        },
    },
};
use crate::{
    buffer_link,
    file_prefix_common::{FUEL, MAX_IMAGE, bind_text, capture_text, check},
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
    fs::{self, File, OpenOptions},
    os::unix::fs::{FileExt, MetadataExt, OpenOptionsExt, PermissionsExt},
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
    directory_file: File,
    file: File,
    path: PathBuf,
    device: u64,
    inode: u64,
    #[cfg(feature = "own-o0-prefix-model")]
    caller: CallerPart<'p>,
    #[cfg(feature = "own-o0-prefix-model")]
    helper: CheckedCompanion<'p>,
    #[cfg(feature = "own-o0-prefix-model")]
    runtime: Vec<u8>,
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
        // The fixed compiler artifacts must live under an owner-only
        // directory from creation, not the process umask default.
        let directory = tempfile::Builder::new()
            .permissions(fs::Permissions::from_mode(0o700))
            .tempdir()
            .map_err(|why| why.to_string())?;
        const NOFOLLOW: i32 = 0o400000;
        const DIRECTORY: i32 = 0o200000;
        let directory_file = OpenOptions::new()
            .read(true)
            .custom_flags(NOFOLLOW | DIRECTORY)
            .open(directory.path())
            .map_err(|why| why.to_string())?;
        let output = directory.path().join("model-only-own-prefix");
        link_file_prefix_parts(caller.object(), &runtime, helper.object(), &output)?;
        // No physical-execution authority. Original held candidate path
        // must be a read-only non-executable regular file.
        let file = OpenOptions::new()
            .read(true)
            .custom_flags(NOFOLLOW)
            .open(&output)
            .map_err(|why| why.to_string())?;
        file.set_permissions(fs::Permissions::from_mode(0o400))
            .map_err(|why| why.to_string())?;
        let path = fs::canonicalize(&output).map_err(|why| why.to_string())?;
        let meta = file.metadata().map_err(|why| why.to_string())?;
        if !meta.is_file() || meta.nlink() != 1 || meta.len() == 0 || meta.len() > MAX_IMAGE {
            return Err(err("original retained image extent/identity differs"));
        }
        let mut bytes =
            vec![0; usize::try_from(meta.len()).map_err(|_| err("retained image length"))?];
        file.read_exact_at(&mut bytes, 0)
            .map_err(|why| why.to_string())?;
        bind_text(&bytes, &captures)?;
        helper.audit_linked_image(proof, &bytes)?;
        caller.recheck()?;
        let result = Self {
            proof,
            bytes,
            directory,
            directory_file,
            file,
            path,
            device: meta.dev(),
            inode: meta.ino(),
            #[cfg(feature = "own-o0-prefix-model")]
            caller,
            #[cfg(feature = "own-o0-prefix-model")]
            helper,
            #[cfg(feature = "own-o0-prefix-model")]
            runtime,
        };
        result.check_bytes()?;
        Ok(result)
    }
    fn check_bytes(&self) -> R<()> {
        self.check_mode(0o400)
    }
    fn check_mode(&self, mode: u32) -> R<()> {
        self.readback(mode).map(|_| ())
    }
    fn readback(&self, mode: u32) -> R<Vec<u8>> {
        if mode != 0o400 && !(cfg!(test) && mode == 0o500) {
            return Err(err("unexpected model file mode"));
        }
        let dir = self
            .directory_file
            .metadata()
            .map_err(|why| why.to_string())?;
        let named_dir =
            fs::symlink_metadata(self.directory.path()).map_err(|why| why.to_string())?;
        let held = self.file.metadata().map_err(|why| why.to_string())?;
        let named = fs::symlink_metadata(&self.path).map_err(|why| why.to_string())?;
        if !dir.is_dir()
            || !named_dir.is_dir()
            || (dir.dev(), dir.ino(), dir.uid())
                != (named_dir.dev(), named_dir.ino(), named_dir.uid())
            || dir.mode() & 0o7777 != 0o700
            || named_dir.mode() & 0o7777 != 0o700
            || !held.is_file()
            || !named.is_file()
            || held.dev() != self.device
            || held.ino() != self.inode
            || (held.dev(), held.ino(), held.uid()) != (named.dev(), named.ino(), named.uid())
            || held.uid() != dir.uid()
            || held.nlink() != 1
            || named.nlink() != 1
            || held.mode() & 0o7777 != mode
            || named.mode() & 0o7777 != mode
            || held.len() != self.bytes.len() as u64
            || named.len() != held.len()
            || held.len() == 0
            || held.len() > MAX_IMAGE
            || fs::canonicalize(&self.path).map_err(|why| why.to_string())? != self.path
            || self.path.parent()
                != Some(
                    fs::canonicalize(self.directory.path())
                        .map_err(|why| why.to_string())?
                        .as_path(),
                )
        {
            return Err(err(
                "held own image or private directory identity/mode/extent differs",
            ));
        }
        let mut actual = vec![0; self.bytes.len()];
        self.file
            .read_exact_at(&mut actual, 0)
            .map_err(|why| why.to_string())?;
        if actual != self.bytes {
            return Err(err("held own image exact readback differs"));
        }
        Ok(actual)
    }
    #[cfg(feature = "own-o0-prefix-model")]
    fn bind_runtime(&self) -> R<OwnO0FilePrefixRuntimeCorrespondence> {
        self.check_bytes()?;
        let result = bind_prefix_file_runtime(
            self.proof,
            &self.caller,
            &self.helper,
            &self.runtime,
            &self.bytes,
        )?;
        self.check_bytes()?;
        Ok(result)
    }
    #[cfg(feature = "own-o0-prefix-model")]
    fn close(self) -> R<()> {
        self.check_bytes()?;
        let Self {
            directory,
            directory_file,
            file,
            ..
        } = self;
        drop(file);
        drop(directory_file);
        directory
            .close()
            .map_err(|why| err(&format!("private directory cleanup: {why}")))
    }
    fn observe(
        &self,
        p: FilePrefixCompositePolicy<'_>,
        fuel: u64,
    ) -> R<ElfFilePrefixCompositeObservation> {
        self.check_bytes()?;
        let observed = observe_bytes(self.proof, &self.bytes, p, fuel);
        self.check_bytes()?;
        observed
    }
}

// Independent replay uses the same held bytes; it does not assemble, link,
// reopen an input file or invoke an executable.
fn observe_bytes(
    proof: &VerifiedFilePrefixComposite,
    bytes: &[u8],
    p: FilePrefixCompositePolicy<'_>,
    fuel: u64,
) -> R<ElfFilePrefixCompositeObservation> {
    let n = proof.acquisition().plan().limit;
    let k = if n == 0 { 2 } else { 3 };
    if p.max_bytes != n || p.allocations.len() > k {
        return Err("file prefix candidate policy outside exact sealed bounds".into());
    }
    if fuel == 0 || fuel > FUEL {
        return Err(err("model fuel outside existing bound"));
    }
    model_closed_file_prefix_composite_elf(bytes, fuel, p)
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
// Full finite matched observations (not merely equal statuses). Only successful
// source completions have an entry; incomplete/fault cases use NegativeEvidence.
#[derive(Clone, Debug, PartialEq, Eq)]
struct CompleteEvidence {
    source: Report,
    source_application: bool,
    source_status: u8,
    helper_calls: u8,
    helper_input: Option<rable_semantics::file_prefix_reference::CopyPrefix>,
    decoded: ElfFilePrefixCompositeObservation,
    exit: u8,
}
impl CompleteEvidence {
    fn from_matched(matched: &compare::Matched) -> R<Self> {
        let (source_application, source_status) = match &matched.reference.completion {
            CompositeCompletion::Application(v) => (true, v.value()),
            CompositeCompletion::Transport(v) => (false, *v as u8),
            _ => return Err(err("nonterminal source cannot seal complete evidence")),
        };
        Ok(Self {
            source: matched.reference.acquisition.clone(),
            source_application,
            source_status,
            helper_calls: matched.reference.helper_calls,
            helper_input: matched.reference.helper_input,
            decoded: matched.actual.clone(),
            exit: matched.exit,
        })
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
enum NegativeClass {
    Incomplete(Incomplete),
    Fault(Fault),
    Policy(&'static str),
}
#[derive(Clone, Debug, PartialEq, Eq)]
struct NegativeEvidence {
    kind: corpus::Negative,
    reference: NegativeClass,
    decoder: String,
}
#[derive(Clone, Debug, PartialEq, Eq)]
enum Phase {
    Complete,
    Negative,
    Scratch {
        content: usize,
        partition: usize,
    },
    #[cfg(feature = "own-o0-prefix-model")]
    Supplied {
        partition: usize,
    },
}
#[derive(Clone, Debug, PartialEq, Eq)]
enum Observation {
    Complete(Box<CompleteEvidence>),
    Negative(NegativeEvidence),
}
#[derive(Clone, Debug, PartialEq, Eq)]
struct Row {
    ordinal: usize,
    phase: Phase,
    policy: corpus::Case,
    observation: Observation,
}
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Accounting {
    complete: usize,
    application: usize,
    transport: usize,
    negative: usize,
    work: u64,
    covered: Vec<(Reason, Option<CloseOutcome>)>,
    exits: BTreeSet<u8>,
    inventory: Vec<Row>,
}
impl Accounting {
    fn complete(
        &mut self,
        proof: &VerifiedFilePrefixComposite,
        phase: Phase,
        case: &corpus::Case,
        observe: &mut impl FnMut(
            FilePrefixCompositePolicy<'_>,
            u64,
        ) -> R<ElfFilePrefixCompositeObservation>,
    ) -> R<compare::Matched> {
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
        let matched = compare::compare_complete(proof, policy, |p| observe(p, fuel))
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
        let mut rows = proof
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
        self.inventory.push(Row {
            ordinal: self.inventory.len(),
            phase,
            policy: case.clone(),
            observation: Observation::Complete(Box::new(CompleteEvidence::from_matched(&matched)?)),
        });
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
            || self.inventory.len() != self.complete + self.negative
            || self
                .inventory
                .iter()
                .enumerate()
                .any(|(i, row)| row.ordinal != i)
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
fn negative(
    proof: &VerifiedFilePrefixComposite,
    kind: corpus::Negative,
    case: &corpus::Case,
    observe: &mut impl FnMut(FilePrefixCompositePolicy<'_>, u64) -> R<ElfFilePrefixCompositeObservation>,
) -> R<NegativeEvidence> {
    use compare::CompareFailure;
    use corpus::Negative as N;
    let reads = case.reads();
    let p = case.policy(&reads);
    let n = proof.acquisition().plan().limit;
    let mut called = false;
    let result = compare::compare_complete(proof, p, |_| {
        called = true;
        Err(err("negative reference must not invoke decoder"))
    });
    let reference = match (kind, result) {
        (
            N::MissingAllocation,
            Err(CompareFailure::Incomplete(v @ Incomplete::Buffer(Inconclusive::Reservation))),
        )
        | (N::MissingRead, Err(CompareFailure::Incomplete(v @ Incomplete::MissingReadResponse))) => {
            NegativeClass::Incomplete(v)
        }
        (
            N::MalformedEmpty,
            Err(CompareFailure::Policy(v @ "supplied data outside bounded profile")),
        )
        | (
            N::ExcessAllocation,
            Err(CompareFailure::Policy(v @ "supplied schedule exceeds bound")),
        )
        | (N::WrongBound, Err(CompareFailure::Policy(v @ "bound differs from exact candidate"))) => {
            NegativeClass::Policy(v)
        }
        (
            N::MalformedCount,
            Err(CompareFailure::Fault(v @ Fault::MalformedData { requested, actual })),
        ) if requested == n.max(1) && actual == requested + 1 => NegativeClass::Fault(v),
        _ => {
            return Err(err(
                "exact original negative reference classification differs",
            ));
        }
    };
    if called {
        return Err(err("negative reference unexpectedly invoked decoder"));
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
    match observe(p, FUEL) {
        Err(actual) if exact_decoder_error(&actual, expected) => Ok(NegativeEvidence {
            kind,
            reference,
            decoder: actual,
        }),
        Err(actual) => Err(format!("own prefix negative {kind:?} differs: {actual}")),
        Ok(_) => Err(err("negative unexpectedly completed")),
    }
}
/// All original complete/negative and literal scratch-partition model
/// rows against one retained linked image. No runtime source file is
/// created, no process execution, no application publication.
#[cfg(all(test, feature = "own-o0-prefix-model"))]
#[derive(Clone, Debug, PartialEq, Eq)]
struct Scratch {
    content: Option<Vec<u8>>,
    expected: u8,
}
#[cfg_attr(
    all(test, feature = "own-o0-prefix-model"),
    derive(Clone, Debug, PartialEq, Eq)
)]
struct Preflight {
    accounting: Accounting,
    #[cfg(all(test, feature = "own-o0-prefix-model"))]
    cases: Vec<Scratch>,
}
#[cfg(test)]
fn preflight(candidate: &Candidate<'_>) -> R<Preflight> {
    candidate.check_bytes()?;
    let observed = preflight_observed(candidate.proof, &mut |p, fuel| candidate.observe(p, fuel));
    candidate.check_bytes()?;
    observed
}
fn preflight_observed(
    proof: &VerifiedFilePrefixComposite,
    observe: &mut impl FnMut(FilePrefixCompositePolicy<'_>, u64) -> R<ElfFilePrefixCompositeObservation>,
) -> R<Preflight> {
    let n = proof.acquisition().plan().limit;
    let mut accounting = Accounting::default();
    for case in corpus::complete(n)? {
        accounting.complete(proof, Phase::Complete, &case, observe)?;
    }
    for (kind, case) in corpus::negatives(n)? {
        if accounting.negative >= corpus::MAX_NEGATIVE {
            return Err(err("negative corpus budget exceeded"));
        }
        let observation = negative(proof, kind, &case, observe)?;
        accounting.inventory.push(Row {
            ordinal: accounting.inventory.len(),
            phase: Phase::Negative,
            policy: case,
            observation: Observation::Negative(observation),
        });
        accounting.negative += 1;
    }
    #[cfg(all(test, feature = "own-o0-prefix-model"))]
    let mut cases = Vec::new();
    let mut count = 0;
    for content in corpus::physical(n)? {
        if count >= 6 {
            return Err(err("fixed scratch case count exceeded"));
        }
        let mut expected = None;
        for (partition, case) in corpus::for_scratch(n, content.as_deref())?
            .into_iter()
            .enumerate()
        {
            let matched = accounting.complete(
                proof,
                Phase::Scratch {
                    content: count,
                    partition,
                },
                &case,
                observe,
            )?;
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
        #[cfg(not(all(test, feature = "own-o0-prefix-model")))]
        let _ = expected;
        #[cfg(all(test, feature = "own-o0-prefix-model"))]
        cases.push(Scratch { content, expected });
    }
    accounting.finish(proof)?;
    if count == 0 {
        return Err(err("fixed scratch corpus absent"));
    }
    Ok(Preflight {
        accounting,
        #[cfg(all(test, feature = "own-o0-prefix-model"))]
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
    data: ReportData,
    seal: Box<ReportData>,
    runtime: OwnO0FilePrefixRuntimeCorrespondence,
    runtime_seal: OwnO0FilePrefixRuntimeCorrespondence,
}
#[cfg(feature = "own-o0-prefix-model")]
#[derive(Clone, Debug, PartialEq, Eq)]
struct ReportData {
    input: Option<Vec<u8>>,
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
        let n = check(proof)?.limit;
        let supplied = corpus::for_scratch(n, self.data.input.as_deref())?;
        if supplied.len() != self.data.input_partitions {
            return Err(err("supplied input partition count differs"));
        }
        if self.data != *self.seal || self.runtime != self.runtime_seal {
            return Err(err("private exact report seal differs"));
        }
        self.data.accounting.finish(proof)
    }
    fn replay(&self, proof: &VerifiedFilePrefixComposite, bytes: &[u8]) -> R<()> {
        self.check_binding(proof)?;
        let regenerated =
            collect_report(proof, self.data.input.as_deref(), &mut |policy, fuel| {
                observe_bytes(proof, bytes, policy, fuel)
            })?;
        if regenerated != self.data {
            return Err(err("same-image original ordered corpus replay differs"));
        }
        Ok(())
    }
    /// Exact separately measured mode001 runtime and sealed caller/companion facts.
    pub fn runtime_correspondence(&self) -> &OwnO0FilePrefixRuntimeCorrespondence {
        &self.runtime
    }
    pub fn complete_cases(&self) -> usize {
        self.data.accounting.complete
    }
    pub fn application_cases(&self) -> usize {
        self.data.accounting.application
    }
    pub fn transport_cases(&self) -> usize {
        self.data.accounting.transport
    }
    pub fn negative_cases(&self) -> usize {
        self.data.accounting.negative
    }
    pub fn covered_terminals(&self) -> usize {
        self.data.accounting.covered.len()
    }
    pub fn decoded_instructions(&self) -> u64 {
        self.data.accounting.work
    }
    pub fn observed_statuses(&self) -> &BTreeSet<u8> {
        &self.data.accounting.exits
    }
    /// Exact result for the supplied simulated input under the bounded
    /// successful-transport partitions (or simulated missing input).
    pub fn input_exit(&self) -> u8 {
        self.data.input_exit
    }
    pub fn input_partitions(&self) -> usize {
        self.data.input_partitions
    }
}

/// Collect the original ordered corpus and the separately supplied finite
/// input on a single image. The exact same limits apply on independent replay.
#[cfg(feature = "own-o0-prefix-model")]
fn collect_report(
    proof: &VerifiedFilePrefixComposite,
    input: Option<&[u8]>,
    observe: &mut impl FnMut(FilePrefixCompositePolicy<'_>, u64) -> R<ElfFilePrefixCompositeObservation>,
) -> R<ReportData> {
    let n = check(proof)?.limit;
    let rows = corpus::for_scratch(n, input)?;
    let input = input.map(<[u8]>::to_vec);
    let mut accounting = preflight_observed(proof, observe)?.accounting;
    let mut expected = None;
    for (partition, case) in rows.iter().enumerate() {
        let matched = accounting.complete(proof, Phase::Supplied { partition }, case, observe)?;
        if expected.is_some_and(|prior| prior != matched.exit) {
            return Err(err("supplied input partition status differs"));
        }
        expected = Some(matched.exit);
    }
    accounting.finish(proof)?;
    Ok(ReportData {
        input,
        accounting,
        input_exit: expected.ok_or_else(|| err("missing supplied input observation"))?,
        input_partitions: rows.len(),
    })
}

/// Shared full model gate: never link, decode or account for a second
/// image to construct the report/artifact. The input is only model data.
#[cfg(feature = "own-o0-prefix-model")]
fn checked_model_candidate<'p>(
    proof: &'p VerifiedFilePrefixComposite,
    input: Option<&[u8]>,
) -> Result<(Candidate<'p>, OwnO0FilePrefixModelReport<'p>), OwnO0Error> {
    let n = check(proof).map_err(OwnO0Error::RouteRejected)?.limit;
    corpus::for_scratch(n, input).map_err(OwnO0Error::RouteRejected)?;
    let candidate = Candidate::new(proof).map_err(OwnO0Error::RouteRejected)?;
    let runtime = candidate
        .bind_runtime()
        .map_err(OwnO0Error::BindingRejected)?;
    let data = collect_report(proof, input, &mut |p, fuel| candidate.observe(p, fuel))
        .map_err(OwnO0Error::ModelRejected)?;
    candidate
        .check_bytes()
        .map_err(OwnO0Error::BindingRejected)?;
    if candidate
        .bind_runtime()
        .map_err(OwnO0Error::BindingRejected)?
        != runtime
    {
        return Err(OwnO0Error::BindingRejected(err(
            "Prefix runtime correspondence changed during original model gate",
        )));
    }
    let result = OwnO0FilePrefixModelReport {
        proof,
        seal: Box::new(data.clone()),
        data,
        runtime,
        runtime_seal: runtime,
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
        .and_then(|(candidate, report)| {
            if candidate
                .bind_runtime()
                .map_err(OwnO0Error::BindingRejected)?
                != report.runtime
            {
                return Err(OwnO0Error::BindingRejected(err(
                    "Prefix runtime correspondence differs before replay",
                )));
            }
            report
                .replay(proof, &candidate.bytes)
                .map_err(OwnO0Error::BindingRejected)?;
            if candidate
                .bind_runtime()
                .map_err(OwnO0Error::BindingRejected)?
                != report.runtime
            {
                return Err(OwnO0Error::BindingRejected(err(
                    "Prefix runtime correspondence differs after replay",
                )));
            }
            candidate.close().map_err(OwnO0Error::BindingRejected)?;
            Ok(report)
        })
        .map_err(|why| match why {
            OwnO0Error::RouteRejected(s)
            | OwnO0Error::ModelRejected(s)
            | OwnO0Error::BindingRejected(s) => s,
        })
}

/// Immutable, finite-model-checked linked image. This is data only, not a
/// NativeReady marker or executable publication authority. A separate
/// opt-in data publication method requires the original proof and a held
/// private directory capability. The actual input is not embedded in code,
/// and the reported observations
/// do not claim equivalence for all possible byte values or I/O schedules.
#[cfg(feature = "own-o0-prefix-model")]
pub struct OwnO0FilePrefixLinkedArtifact<'p> {
    report: OwnO0FilePrefixModelReport<'p>,
    caller: CallerPart<'p>,
    helper: CheckedCompanion<'p>,
    runtime: Box<[u8]>,
    original_runtime: Box<[u8]>,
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
    /// Install exactly this finite-model-checked original FilePrefix image
    /// as one new mode0600 leaf in a checked held private output directory.
    /// Fresh exact proof/caller/companion/runtime/corpus replay and staged
    /// whole-file readback precede atomic no-clobber installation.
    /// This is data-only publication, not Build, Run, native validation
    /// or evidence for all possible source inputs or host read schedules.
    #[cfg(feature = "own-o0-prefix-nonexec-publication")]
    pub fn publish_data(
        &self,
        proof: &VerifiedFilePrefixComposite,
        root: &crate::OwnO0ByteOutputDirectory,
        leaf: &str,
    ) -> Result<(), OwnO0Error> {
        root.publish_prefix_data(self, proof, leaf)
            .map_err(OwnO0Error::BindingRejected)
    }
    /// Recheck the retained source-bound caller, companion and exact linked
    /// image. No filesystem path, runtime input or detached proof is accepted.
    pub fn check_binding(&self, proof: &VerifiedFilePrefixComposite) -> Result<(), OwnO0Error> {
        let check = || -> R<()> {
            self.report.check_binding(proof)?;
            if self.bytes != self.readback
                || self.runtime != self.original_runtime
                || !std::ptr::eq(self.caller.proof(), proof)
                || self.caller.selected() != self.helper.selected()
            {
                return Err(err(
                    "retained whole image or original object binding differs",
                ));
            }
            let bind = || {
                bind_prefix_file_runtime(
                    proof,
                    &self.caller,
                    &self.helper,
                    &self.runtime,
                    &self.bytes,
                )
            };
            if bind()? != self.report.runtime {
                return Err(err("retained Prefix runtime facts differ before replay"));
            }
            self.report.replay(proof, &self.bytes)?;
            if bind()? != self.report.runtime {
                return Err(err("retained Prefix runtime facts differ after replay"));
            }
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
    let readback = candidate
        .readback(0o400)
        .map_err(OwnO0Error::BindingRejected)?;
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
        runtime,
        bytes,
        directory,
        directory_file,
        file,
        ..
    } = candidate;
    drop(file);
    drop(directory_file);
    directory
        .close()
        .map_err(|why| OwnO0Error::BindingRejected(format!("own prefix private cleanup: {why}")))?;
    let artifact = OwnO0FilePrefixLinkedArtifact {
        report,
        caller,
        helper,
        original_runtime: runtime.clone().into_boxed_slice(),
        runtime: runtime.into_boxed_slice(),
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

#[cfg(all(test, feature = "own-o0-prefix-model"))]
#[path = "file_prefix_own_runtime_metadata.rs"]
mod runtime_metadata;
#[cfg(all(test, feature = "own-o0-prefix-model"))]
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
    fn exact_prefix_runtime_companion_loader_and_held_inode_mutations_no_launch() {
        use object_reader::{
            Object, ObjectSection, ObjectSymbol, RelocationFlags, SectionKind, SymbolKind,
            read::elf::ElfFile64,
        };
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
        let candidate = Candidate::new(&proof).unwrap();
        let facts = candidate.bind_runtime().unwrap();
        assert_eq!(
            (
                facts.runtime_functions,
                facts.relative_text,
                facts.absolute_text,
                facts.signed_absolute_text
            ),
            (12, 230, 67, 29)
        );
        assert_eq!(
            (
                facts.state_bytes,
                facts.files_bytes,
                facts.original_string_bytes,
                facts.linked_string_bytes,
                facts.original_unwind_references
            ),
            (520, 392, 15, 14, 12)
        );
        assert_eq!(
            (
                facts.table_bytes,
                facts.linked_rodata_bytes,
                facts.alignment_padding_bytes,
                facts.caller_relocations,
                facts.companion_functions,
                facts.companion_relocations
            ),
            (63, 79, 2, 74, 3, 2)
        );
        let bind = |runtime: &[u8], image: &[u8]| {
            bind_prefix_file_runtime(&proof, &candidate.caller, &candidate.helper, runtime, image)
        };
        let prepared = crate::o0::implicit_file_runtime_binding::PreparedPrefixRuntime::new(
            &proof,
            &candidate.caller,
            &candidate.helper,
            &candidate.runtime,
        )
        .unwrap();
        assert_eq!(bind(&candidate.runtime, &candidate.bytes).unwrap(), facts);
        assert_eq!(prepared.bind_image(&candidate.bytes).unwrap(), facts);
        #[cfg(feature = "own-o0-file-buffer-model")]
        assert!(
            crate::o0::implicit_file_runtime_binding::ordinary_path_valid_rejects_prefix_image(
                &candidate.runtime,
                &candidate.bytes
            )
        );
        let elf = ElfFile64::<object_reader::Endianness>::parse(&*candidate.bytes).unwrap();
        let arc = |file: &ElfFile64<'_, object_reader::Endianness>, name: &str| {
            let s = file.symbols().find(|s| s.name() == Ok(name)).unwrap();
            let sec = file.section_by_index(s.section_index().unwrap()).unwrap();
            usize::try_from(sec.file_range().unwrap().0 + s.address() - sec.address()).unwrap()
        };
        let org = ElfFile64::<object_reader::Endianness>::parse(&*candidate.runtime).unwrap();
        let state_names = org
            .symbols()
            .filter(|s| s.kind() == SymbolKind::Data && s.is_definition())
            .map(|s| s.name().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(state_names.len(), 2);
        let ro = elf.section_by_name(".rodata").unwrap();
        let ro_at = usize::try_from(ro.file_range().unwrap().0).unwrap();
        // Every measured text relocation field from all three separate
        // retained originals independently located in its exact named linked
        // function. No guessed table address or fallback symbol scope.
        for (object, expected) in [
            (candidate.runtime.as_slice(), 326),
            (candidate.caller.object(), 74),
            (candidate.helper.object(), 2),
        ] {
            let original = ElfFile64::<object_reader::Endianness>::parse(object).unwrap();
            let mut offsets = BTreeSet::new();
            let mut representative_by_kind = std::collections::BTreeMap::new();
            for sec in original
                .sections()
                .filter(|s| s.kind() == SectionKind::Text)
            {
                for (offset, relocation) in sec.relocations() {
                    let address = sec.address() + offset;
                    let mut owners = original.symbols().filter(|s| {
                        s.is_definition()
                            && s.kind() == SymbolKind::Text
                            && s.section_index() == Some(sec.index())
                            && s.address() <= address
                            && address < s.address() + s.size()
                    });
                    let owner = owners.next().unwrap();
                    assert!(owners.next().is_none());
                    let destination = arc(&elf, owner.name().unwrap())
                        + usize::try_from(address - owner.address()).unwrap();
                    assert!(offsets.insert(destination));
                    let RelocationFlags::Elf { r_type } = relocation.flags() else {
                        panic!("expected exact ELF relocation category");
                    };
                    representative_by_kind.entry(r_type).or_insert(destination);
                }
            }
            assert_eq!(offsets.len(), expected);
            assert_eq!(
                representative_by_kind.len(),
                if expected == 326 { 3 } else { 1 }
            );
            let mut changed = candidate.bytes.clone();
            for at in offsets {
                changed[at] ^= 1;
                let result = prepared.bind_image(&changed);
                assert!(result.is_err(), "changed original relocation site {at:#x}");
                // Both entry paths reject the same image in each of the
                // runtime PC32/ABS32/ABS32S, caller and companion families.
                if representative_by_kind.values().any(|&site| site == at) {
                    assert_eq!(bind(&candidate.runtime, &changed), result);
                }
                changed[at] ^= 1;
            }
        }
        // Independently changed original runtime body, actual initializer,
        // readonly table/string bytes, START and program-header permissions.
        let mut runtime = candidate.runtime.clone();
        runtime[arc(&org, "rable_file_path_valid")] ^= 1;
        assert!(bind(&runtime, &candidate.bytes).is_err());
        let phoff = usize::try_from(u64::from_le_bytes(
            candidate.bytes[32..40].try_into().unwrap(),
        ))
        .unwrap();
        let mut changed = candidate.bytes.clone();
        for at in [
            arc(&elf, "_start") + 1,
            arc(&elf, "rable_main"),
            arc(&elf, "rable_entry_scalar"),
            arc(&elf, "rable_fn_0"),
            arc(&elf, "rable_fn_1"),
            arc(&elf, state_names[0]),
            arc(&elf, state_names[1]),
            phoff + 56 + 4,
            phoff + 2 * 56 + 4,
            phoff + 3 * 56 + 4,
            phoff + 4 * 56 + 4,
        ]
        .into_iter()
        .chain(ro_at..ro_at + usize::try_from(ro.size()).unwrap())
        {
            changed[at] ^= 1;
            let result = prepared.bind_image(&changed);
            assert!(
                result.is_err(),
                "changed linked source/state/table/load byte {at:#x}"
            );
            // Full fresh equivalence on each non-readonly mutation and
            // one representative of each measured string, alignment gap,
            // and three table regions (14 string + 2 gap + 3*21 bytes).
            // All remaining RO bytes still receive the same image audit.
            if !(ro_at..ro_at + usize::try_from(ro.size()).unwrap()).contains(&at)
                || [0, 14, 16, 37, 58].contains(&(at - ro_at))
            {
                assert_eq!(bind(&candidate.runtime, &changed), result);
            }
            changed[at] ^= 1;
        }
        assert_eq!(prepared.bind_image(&changed).unwrap(), facts);
        assert_eq!(bind(&candidate.runtime, &changed).unwrap(), facts);
        drop(prepared);
        // Held path substitution, permissions and external alias inside this
        // one private test directory, without running any generated code.
        candidate
            .directory_file
            .set_permissions(fs::Permissions::from_mode(0o755))
            .unwrap();
        assert!(candidate.check_bytes().is_err());
        candidate
            .directory_file
            .set_permissions(fs::Permissions::from_mode(0o700))
            .unwrap();
        candidate
            .file
            .set_permissions(fs::Permissions::from_mode(0o600))
            .unwrap();
        assert!(candidate.check_bytes().is_err());
        candidate
            .file
            .set_permissions(fs::Permissions::from_mode(0o400))
            .unwrap();
        let alias = candidate.directory.path().join("test-private-alias");
        fs::hard_link(&candidate.path, &alias).unwrap();
        assert!(candidate.check_bytes().is_err());
        fs::remove_file(alias).unwrap();
        let saved = candidate.directory.path().join("test-private-original");
        fs::rename(&candidate.path, &saved).unwrap();
        fs::write(&candidate.path, &candidate.bytes).unwrap();
        fs::set_permissions(&candidate.path, fs::Permissions::from_mode(0o400)).unwrap();
        assert!(candidate.check_bytes().is_err());
        fs::remove_file(&candidate.path).unwrap();
        fs::rename(saved, &candidate.path).unwrap();
        assert_eq!(candidate.readback(0o400).unwrap(), candidate.bytes);
        candidate.close().unwrap();
    }

    #[cfg(feature = "own-o0-prefix-model")]
    #[test]
    fn exact_same_image_report_replay_rejects_paired_inventory_and_input_mutations_no_launch() {
        let a = include_str!(
            "../../../rable-mir/tests/fixtures/file-prefix/acquire-prefix-draft.rb.txt"
        );
        let b = include_str!(
            "../../../rable-mir/tests/fixtures/file-prefix/composite-entry-draft.rb.txt"
        );
        let source = format!("{a}\n{b}")
            .replace("\r\n", "\n")
            .replace(
                "vec_try_reserve(&mut main_bytes, 16)",
                "vec_try_reserve(&mut main_bytes, 1)",
            )
            .replace("total < 16", "total < 1")
            .replace("total <= 16", "total <= 1")
            .replace(
                "proof_cap(&main_bytes) == 16",
                "proof_cap(&main_bytes) == 1",
            )
            .replace("16 - total", "1 - total")
            .replace("total == 16", "total == 1");
        let original =
            check_file_prefix_composite_source(&rable_syntax::parse(&source).unwrap()).unwrap();
        let proof = verify_file_prefix_composite(&original).unwrap();
        let mut input = vec![b'A'];
        let (candidate, mut report) = checked_model_candidate(&proof, Some(&input)).unwrap();
        input[0] = b'B';
        assert_eq!(report.data.input.as_deref(), Some(b"A".as_slice()));
        report.replay(&proof, &candidate.bytes).unwrap();
        let good = report.data.clone();
        let inv = &good.accounting.inventory;
        let complete = corpus::complete(1).unwrap();
        let negatives = corpus::negatives(1).unwrap();
        let physical = corpus::physical(1).unwrap();
        let mut expected = Vec::new();
        for case in complete {
            expected.push((Phase::Complete, case));
        }
        for (_, case) in negatives {
            expected.push((Phase::Negative, case));
        }
        for (content, bytes) in physical.iter().enumerate() {
            for (partition, case) in corpus::for_scratch(1, bytes.as_deref())
                .unwrap()
                .into_iter()
                .enumerate()
            {
                expected.push((Phase::Scratch { content, partition }, case));
            }
        }
        for (partition, case) in corpus::for_scratch(1, Some(b"A"))
            .unwrap()
            .into_iter()
            .enumerate()
        {
            expected.push((Phase::Supplied { partition }, case));
        }
        assert_eq!(inv.len(), expected.len());
        for (ordinal, (row, (phase, policy))) in inv.iter().zip(expected).enumerate() {
            assert_eq!(row.ordinal, ordinal);
            assert_eq!(row.phase, phase);
            assert_eq!(row.policy, policy);
            assert_eq!(
                matches!(row.observation, Observation::Negative(_)),
                row.phase == Phase::Negative
            );
        }
        let first_negative = inv
            .iter()
            .position(|row| row.phase == Phase::Negative)
            .unwrap();
        // Missing-allocation rows are distinct policies with the same class;
        // duplicate status/class does not justify collapsing or swapping them.
        assert_ne!(inv[first_negative].policy, inv[first_negative + 1].policy);
        assert_eq!(report.negative_cases(), 7);
        assert_eq!(report.input_partitions(), 1);
        let last = inv.len() - 1;
        // First prove that the private seal itself rejects unpaired changes.
        report.data.input_exit ^= 1;
        assert!(report.check_binding(&proof).is_err());
        report.data = good.clone();
        for mutate in [
            (|data: &mut ReportData| data.input = Some(vec![b'B'])) as fn(&mut ReportData),
            |data| data.input_exit ^= 1,
            |data| data.input_partitions += 1,
            |data| data.accounting.complete += 1,
            |data| data.accounting.inventory[0].ordinal += 1,
        ] {
            mutate(&mut report.data);
            *report.seal = report.data.clone();
            assert!(report.replay(&proof, &candidate.bytes).is_err());
            report.data = good.clone();
        }
        // A coordinated negative-policy substitution cannot pass a fresh
        // execution of the original ordered corpus on exactly the old bytes.
        report.data.accounting.inventory[first_negative].policy =
            inv[first_negative + 1].policy.clone();
        *report.seal = report.data.clone();
        assert!(report.replay(&proof, &candidate.bytes).is_err());
        report.data = good.clone();
        let Observation::Negative(negative) =
            &mut report.data.accounting.inventory[first_negative].observation
        else {
            panic!("negative evidence absent")
        };
        negative.reference = NegativeClass::Incomplete(Incomplete::MissingReadResponse);
        *report.seal = report.data.clone();
        assert!(report.replay(&proof, &candidate.bytes).is_err());
        report.data = good.clone();
        let Observation::Complete(complete) =
            &mut report.data.accounting.inventory[last].observation
        else {
            panic!("supplied complete evidence absent")
        };
        complete.decoded.file.elf.instructions += 1;
        *report.seal = report.data.clone();
        assert!(report.replay(&proof, &candidate.bytes).is_err());
        report.data = good.clone();
        *report.seal = good;
        report.replay(&proof, &candidate.bytes).unwrap();
        candidate.check_bytes().unwrap();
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
        // Paired runtime fact substitution still fails independent binding.
        artifact.report.runtime.runtime_functions ^= 1;
        artifact.report.runtime_seal.runtime_functions ^= 1;
        assert!(artifact.check_binding(&proof).is_err());
        artifact.report.runtime.runtime_functions ^= 1;
        artifact.report.runtime_seal.runtime_functions ^= 1;
        // Retained original runtime copies cannot both differ from the actual
        // linked bytes and retain correspondence (no relink).
        use object_reader::{Object, ObjectSection, ObjectSymbol, read::elf::ElfFile64};
        let raw = ElfFile64::<object_reader::Endianness>::parse(&*artifact.runtime).unwrap();
        let function = raw
            .symbols()
            .find(|f| f.name() == Ok("rable_file_path_valid"))
            .unwrap();
        let sec = raw
            .section_by_index(function.section_index().unwrap())
            .unwrap();
        let at = usize::try_from(sec.file_range().unwrap().0 + function.address() - sec.address())
            .unwrap();
        artifact.runtime[at] ^= 1;
        artifact.original_runtime[at] ^= 1;
        assert!(artifact.check_binding(&proof).is_err());
        artifact.runtime[at] ^= 1;
        artifact.original_runtime[at] ^= 1;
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
        #[cfg(feature = "own-o0-prefix-nonexec-publication")]
        {
            let tmp = tempfile::tempdir().unwrap();
            fs::set_permissions(tmp.path(), fs::Permissions::from_mode(0o700)).unwrap();
            let root = crate::OwnO0ByteOutputDirectory::open_private(tmp.path()).unwrap();
            assert!(artifact.publish_data(&proof, &root, "changed").is_err());
            assert_eq!(fs::read_dir(tmp.path()).unwrap().count(), 0);
        }
    }
}
