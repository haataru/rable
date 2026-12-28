//! Same-original bounded FilePrefix model gate for the own O0 caller.
//! Intended as a test-only child of file_prefix_composite_fixture. The
//! old comparator, corpus, runtime and startup remain authoritative. No
//! host process, native-ready marker or public build route is produced.
use super::{
    FUEL, bind_text, buffer_link, capture_text, check, compare, corpus, link_file_prefix_parts,
    read_image,
};
use crate::o0::file_prefix_reloc::caller_part;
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

// Explicitly fail closed until the independently reviewed conditional
// companion exists. No bytes can construct this token; a subsequent
// integrated change replaces this seam with the exact own-O0 sealed
// Candidate::build/check/audit_linked_image, not with helper_object().
struct CheckedCompanion<'p> {
    proof: &'p VerifiedFilePrefixComposite,
    selected: usize,
    object: Vec<u8>,
}
impl<'p> CheckedCompanion<'p> {
    fn build(_proof: &'p VerifiedFilePrefixComposite) -> R<Self> {
        Err(err("checked own conditional companion unavailable"))
    }
    fn check(&self, proof: &VerifiedFilePrefixComposite) -> R<()> {
        if !std::ptr::eq(self.proof, proof) || self.selected != proof.private_abi()?.wrapper_index()
        {
            return Err(err("conditional companion source identity differs"));
        }
        Err(err("checked own conditional companion unavailable"))
    }
    fn audit_linked_image(&self, proof: &VerifiedFilePrefixComposite, _image: &[u8]) -> R<()> {
        self.check(proof)
    }
}
struct Candidate<'p> {
    proof: &'p VerifiedFilePrefixComposite,
    bytes: Vec<u8>,
    directory: tempfile::TempDir,
    path: PathBuf,
    device: u64,
    inode: u64,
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
        if !std::ptr::eq(caller.proof(), proof) || caller.selected() != helper.selected {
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
        link_file_prefix_parts(caller.object(), &runtime, &helper.object, &output)?;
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
        };
        result.check_bytes()?;
        Ok(result)
    }
    fn check_bytes(&self) -> R<()> {
        let meta = fs::symlink_metadata(&self.path).map_err(|why| why.to_string())?;
        if !meta.is_file()
            || meta.dev() != self.device
            || meta.ino() != self.inode
            || meta.permissions().mode() & 0o7777 != 0o400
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
fn verify(proof: &VerifiedFilePrefixComposite) -> R<Accounting> {
    let candidate = Candidate::new(proof)?;
    let n = proof.acquisition().plan().limit;
    let mut accounting = Accounting::default();
    for case in corpus::complete(n)? {
        accounting.complete(&candidate, &case)?;
    }
    for (kind, case) in corpus::negatives(n)? {
        if accounting.negative >= corpus::MAX_NEGATIVE {
            return Err(err("negative corpus budget exceeded"));
        }
        negative(&candidate, kind, &case)?;
        accounting.negative += 1;
    }
    for content in corpus::physical(n)? {
        let mut expected = None;
        for case in corpus::for_scratch(n, content.as_deref())? {
            let matched = accounting.complete(&candidate, &case)?;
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
        if expected.is_none() {
            return Err(err("original scratch row absent"));
        }
    }
    accounting.finish(proof)?;
    candidate.check_bytes()?;
    Ok(accounting)
}
#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::file_prefix_composite::verify_file_prefix_composite;
    use rable_mir::file_prefix_composite::check_file_prefix_composite_source;
    #[test]
    fn missing_own_conditional_companion_stops_without_linking() {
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
        assert_eq!(
            verify(&proof).unwrap_err(),
            err("checked own conditional companion unavailable")
        );
        assert!(exact_decoder_error("read at 0x1234 (Syscall)", "read"));
        assert!(!exact_decoder_error("fuel exhausted", "read"));
    }
}
