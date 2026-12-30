//! Explicit proof-bound direct exclusive scoped-loan linked model report.
//! Uses the original own caller and compiler-owned plain runtime; no fixture
//! whitelist, legacy emitter, path publication or generated process.
//! Separate immutable model data retains the exact bounded report and replay.
use super::{
    experimental::OwnO0Error,
    experimental_scoped::OwnO0ScopedObjectRoute,
    typed_resource_abi::{TypedProfile, TypedResourceAbi},
    typed_scoped_descriptor::{exhausted, single},
    typed_text_loan_reloc::Candidate,
    typed_vector_retained::{FUEL, Retained},
    typed_vector_runtime_binding::{RuntimeCorrespondence, bind_fixed_runtime, bind_startup},
};
use crate::scoped_loan_compare::{compare_complete, compare_reference_graph};
use rable_logic::{
    ComposedByteCompletion, ComposedByteReport, PreparedScopedLoanMachineLayout,
    ScopedLoanMachineAbi, SequenceByteError, evaluate_scoped_loan_byte_graph,
};
use rable_mir::owned_sequence::{LoanMode, MAX_WORK, Value};
use rable_semantics::{
    ResourceFixtureAllocation as A, ScopedMachineObservation, model_closed_scoped_typed_elf,
    owned_sequence_reference::{Incomplete, ModuleCompletion, run_module},
    resource_reference::ReserveResponse as R,
};
use std::collections::BTreeSet;

fn err(reason: &str) -> String {
    format!("own O0 direct exclusive scoped-loan model: {reason}")
}

/// The exact complete decoded loan restoration history, or existing bounded
/// allocation exhaustion classification. Incomplete evidence has no decoded
/// partial owner snapshot or restoration authority; consult source_history.
#[derive(Debug, Eq, PartialEq)]
pub enum OwnO0ScopedLoanOutcome {
    Returned(Box<ScopedMachineObservation>),
    Incomplete { consumed: usize, diagnostic: String },
}

#[derive(Debug, Eq, PartialEq)]
pub struct OwnO0ScopedLoanHistory {
    schedule: Vec<A>,
    source: ComposedByteReport,
    outcome: OwnO0ScopedLoanOutcome,
}
impl OwnO0ScopedLoanHistory {
    pub fn schedule(&self) -> &[A] {
        &self.schedule
    }
    /// Original source prefix checked against the independent source reference.
    pub fn source_history(&self) -> &ComposedByteReport {
        &self.source
    }
    pub fn outcome(&self) -> &OwnO0ScopedLoanOutcome {
        &self.outcome
    }
}

/// Data-only report of one exact sealed direct exclusive single lender
/// source proof. No native-ready promise, linked bytes or user pathname.
#[derive(Debug)]
pub struct OwnO0ScopedLoanModelReport<'proof> {
    proof: &'proof PreparedScopedLoanMachineLayout<'proof>,
    histories: Vec<OwnO0ScopedLoanHistory>,
    statuses: BTreeSet<u8>,
    runtime: RuntimeCorrespondence,
}
impl OwnO0ScopedLoanModelReport<'_> {
    pub fn route(&self) -> OwnO0ScopedObjectRoute {
        OwnO0ScopedObjectRoute::ScopedLoan
    }
    pub fn check_binding(
        &self,
        proof: &PreparedScopedLoanMachineLayout<'_>,
        route: OwnO0ScopedObjectRoute,
    ) -> Result<(), OwnO0Error> {
        if !std::ptr::eq(self.proof, proof) || self.route() != route {
            return Err(OwnO0Error::BindingRejected(err(
                "original direct exclusive proof or route differs",
            )));
        }
        Ok(())
    }
    fn same_evidence(&self, original: &Self) -> bool {
        std::ptr::eq(self.proof, original.proof)
            && self.histories == original.histories
            && self.statuses == original.statuses
            && self.runtime == original.runtime
    }
    pub fn histories(&self) -> &[OwnO0ScopedLoanHistory] {
        &self.histories
    }
    pub fn history_counts(&self) -> (usize, usize) {
        let complete = self
            .histories
            .iter()
            .filter(|h| matches!(h.outcome, OwnO0ScopedLoanOutcome::Returned(_)))
            .count();
        (complete, self.histories.len() - complete)
    }
    pub fn checked_statuses(&self) -> &BTreeSet<u8> {
        &self.statuses
    }
    /// Exact original plain runtime object-to-image correspondence counts:
    /// functions, PC32, absolute32, signed absolute32, STATE bytes, unwind
    /// reference inventory. The embedded Rust compiler/runtime provider is
    /// trusted input, not a fully verified compiler or unwind rewriter.
    pub fn runtime_correspondence_counts(&self) -> (usize, usize, usize, usize, u64, usize) {
        let r = self.runtime;
        (
            r.functions,
            r.relative,
            r.absolute,
            r.signed_absolute,
            r.state_bytes,
            r.unwind_relocations,
        )
    }
}

fn direct_exclusive(
    proof: &PreparedScopedLoanMachineLayout<'_>,
    route: OwnO0ScopedObjectRoute,
) -> bool {
    if route != OwnO0ScopedObjectRoute::ScopedLoan
        || proof.capacity_limit() != 64
        || proof.max_growth_responses() > 1
        || proof.frames().len() != 2
        || proof.max_depth() != 2
        || proof.max_activations() != 2
    {
        return false;
    }
    let Some(entry) = proof
        .frames()
        .iter()
        .find(|f| f.function() == proof.entry())
    else {
        return false;
    };
    let Some(helper) = proof
        .frames()
        .iter()
        .find(|f| f.function() != proof.entry())
    else {
        return false;
    };
    let ScopedLoanMachineAbi::LoanUnit {
        mode: LoanMode::Exclusive,
        shape,
        param,
    } = helper.abi()
    else {
        return false;
    };
    let mut calls = entry.calls();
    let Some(call) = calls.next() else {
        return false;
    };
    entry.abi() == ScopedLoanMachineAbi::EntryU8
        && calls.next().is_none()
        && helper.calls().next().is_none()
        && call.site.function == entry.function()
        && call.callee == helper.function()
        && call.mode == LoanMode::Exclusive
        && call.shape == shape
        && call.holder == param
}

struct CheckedLoan<'proof> {
    report: OwnO0ScopedLoanModelReport<'proof>,
    runtime: Vec<u8>,
    caller: Vec<u8>,
    held: Retained,
}

fn checked_model_candidate<'proof>(
    proof: &'proof PreparedScopedLoanMachineLayout<'proof>,
    route: OwnO0ScopedObjectRoute,
) -> Result<CheckedLoan<'proof>, OwnO0Error> {
    if !direct_exclusive(proof, route) {
        return Err(OwnO0Error::RouteRejected(err(
            "outside exact direct exclusive single-lender profile",
        )));
    }
    let abi =
        TypedResourceAbi::new(TypedProfile::Loan(proof)).map_err(OwnO0Error::RouteRejected)?;
    let candidate = Candidate::build(&abi).map_err(OwnO0Error::RouteRejected)?;
    candidate.check(&abi).map_err(OwnO0Error::BindingRejected)?;
    let runtime = crate::buffer_link::compile_buffer_runtime(false, false)
        .map_err(OwnO0Error::BindingRejected)?;
    candidate
        .validate_fixed_runtime(&runtime)
        .map_err(OwnO0Error::BindingRejected)?;
    let held = Retained::link(candidate.object(), &runtime).map_err(OwnO0Error::BindingRejected)?;
    let report = observe_original(proof, &candidate, &runtime, &held.bytes, || held.check())?;
    Ok(CheckedLoan {
        report,
        runtime,
        caller: candidate.object().to_vec(),
        held,
    })
}

// The original bounded source, independent reference and decoded histories
// are recomputed from the proof on the same immutable bytes. The callback
// checks the retained original inode during initial gate/replay; an in-memory
// artifact instead has an independent byte-for-byte readback seal.
fn observe_original<'proof>(
    proof: &'proof PreparedScopedLoanMachineLayout<'proof>,
    candidate: &Candidate<'_, '_>,
    runtime: &[u8],
    bytes: &[u8],
    check_bytes: impl Fn() -> Result<(), String>,
) -> Result<OwnO0ScopedLoanModelReport<'proof>, OwnO0Error> {
    if !direct_exclusive(proof, OwnO0ScopedObjectRoute::ScopedLoan) {
        return Err(OwnO0Error::RouteRejected(err(
            "outside exact direct exclusive single-lender profile",
        )));
    }
    let descriptor = single(candidate, proof).map_err(OwnO0Error::BindingRejected)?;
    check_bytes().map_err(OwnO0Error::BindingRejected)?;
    candidate
        .validate_fixed_runtime(runtime)
        .map_err(OwnO0Error::BindingRejected)?;
    candidate
        .bind_linked_image(bytes)
        .map_err(OwnO0Error::BindingRejected)?;
    bind_startup(bytes).map_err(OwnO0Error::BindingRejected)?;
    let facts = bind_fixed_runtime(runtime, bytes).map_err(OwnO0Error::BindingRejected)?;
    let growth = proof.max_growth_responses();
    let schedules = if growth == 1 {
        vec![vec![], vec![A::Denied], vec![A::Available]]
    } else {
        vec![vec![]]
    };
    let graph = proof.graph();
    let mut histories = Vec::new();
    let mut statuses = BTreeSet::new();
    for schedule in schedules {
        let choices = schedule
            .iter()
            .map(|a| match a {
                A::Denied => R::Denied,
                A::Available => R::Available,
            })
            .collect::<Vec<_>>();
        let source = evaluate_scoped_loan_byte_graph(graph, &choices);
        let reference = run_module(graph.verified_module().module(), &choices, MAX_WORK as u64)
            .map_err(|why| {
                OwnO0Error::ModelRejected(err(&format!(
                    "independent source reference rejected: {why:?}"
                )))
            })?;
        compare_reference_graph(graph, &source, &reference).map_err(OwnO0Error::ModelRejected)?;
        check_bytes().map_err(OwnO0Error::BindingRejected)?;
        let actual = model_closed_scoped_typed_elf(
            bytes,
            FUEL,
            &descriptor.plan,
            &descriptor.helpers,
            &descriptor.edges,
            &schedule,
        );
        check_bytes().map_err(OwnO0Error::BindingRejected)?;
        let outcome = match source.completion {
            ComposedByteCompletion::Returned(status) => {
                if reference.completion != ModuleCompletion::Returned(Some(Value::U8(status)))
                    || source.responses_consumed + source.unused_responses != schedule.len()
                    || !source.live.is_empty()
                    || !reference.live.is_empty()
                {
                    return Err(OwnO0Error::ModelRejected(err(
                        "exact returning source/reference differs",
                    )));
                }
                let observed = actual.map_err(OwnO0Error::ModelRejected)?;
                compare_complete(proof, &descriptor.plan, &source, &observed, status)
                    .map_err(OwnO0Error::ModelRejected)?;
                let [start, end] = observed.loans.as_slice() else {
                    return Err(OwnO0Error::ModelRejected(err(
                        "not exactly one restored direct loan",
                    )));
                };
                if !start.edge.begin
                    || end.edge.begin
                    || start.binding != end.binding
                    || start.binding.helper.access
                        != rable_semantics::ScopedMachineAccess::Exclusive
                {
                    return Err(OwnO0Error::ModelRejected(err(
                        "direct exclusive loan restoration differs",
                    )));
                }
                statuses.insert(status);
                OwnO0ScopedLoanOutcome::Returned(Box::new(observed))
            }
            ComposedByteCompletion::Stopped {
                error: SequenceByteError::MissingResponse,
                ..
            } => {
                if schedule.len() >= growth
                    || source.responses_consumed != schedule.len()
                    || source.unused_responses != 0
                    || reference.completion
                        != ModuleCompletion::Incomplete(Incomplete::MissingReserveResponse)
                {
                    return Err(OwnO0Error::ModelRejected(err(
                        "original typed missing response differs",
                    )));
                }
                let diagnostic = match actual {
                    Err(diagnostic) if exhausted(&diagnostic) => diagnostic,
                    _ => {
                        return Err(OwnO0Error::ModelRejected(err(
                            "decoded missing response classification differs",
                        )));
                    }
                };
                OwnO0ScopedLoanOutcome::Incomplete {
                    consumed: schedule.len(),
                    diagnostic,
                }
            }
            _ => {
                return Err(OwnO0Error::ModelRejected(err(
                    "unexpected source history completion",
                )));
            }
        };
        histories.push(OwnO0ScopedLoanHistory {
            schedule,
            source,
            outcome,
        });
    }
    check_bytes().map_err(OwnO0Error::BindingRejected)?;
    candidate
        .bind_linked_image(bytes)
        .map_err(OwnO0Error::BindingRejected)?;
    bind_startup(bytes).map_err(OwnO0Error::BindingRejected)?;
    candidate
        .validate_fixed_runtime(runtime)
        .map_err(OwnO0Error::BindingRejected)?;
    if bind_fixed_runtime(runtime, bytes).map_err(OwnO0Error::BindingRejected)? != facts {
        return Err(OwnO0Error::BindingRejected(err(
            "runtime correspondence changed",
        )));
    }
    let report = OwnO0ScopedLoanModelReport {
        proof,
        histories,
        statuses,
        runtime: facts,
    };
    let full = 1usize << growth;
    if report.history_counts() != (full, full - 1) || report.statuses.is_empty() {
        return Err(OwnO0Error::ModelRejected(err(
            "exact direct exclusive complete/incomplete inventory differs",
        )));
    }
    report.check_binding(proof, OwnO0ScopedObjectRoute::ScopedLoan)?;
    Ok(report)
}

/// Report-only API, unchanged: exact original caller and checked plain
/// runtime, two frames/depth/activations, one direct exclusive loan, cap64,
/// at most one abstract growth response, no linked bytes or execution.
pub fn validate_experimental_own_scoped_loan_model<'proof>(
    proof: &'proof PreparedScopedLoanMachineLayout<'proof>,
    route: OwnO0ScopedObjectRoute,
) -> Result<OwnO0ScopedLoanModelReport<'proof>, OwnO0Error> {
    Ok(checked_model_candidate(proof, route)?.report)
}

/// Immutable data-only linked image for the exact sealed direct exclusive
/// source proof and complete finite schedule inventory. This is not a native
/// execution, publication, arbitrary lifetime or unrestricted borrower proof.
/// The trusted compiler-owned plain runtime, its original text/relocations
/// and initial STATE are bound using the existing independent checker.
pub struct OwnO0ScopedLoanLinkedArtifact<'proof> {
    proof: &'proof PreparedScopedLoanMachineLayout<'proof>,
    caller: Box<[u8]>,
    runtime: Box<[u8]>,
    original_runtime: Box<[u8]>,
    bytes: Box<[u8]>,
    readback: Box<[u8]>,
    report: OwnO0ScopedLoanModelReport<'proof>,
    report_seal: OwnO0ScopedLoanModelReport<'proof>,
}
impl std::fmt::Debug for OwnO0ScopedLoanLinkedArtifact<'_> {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        out.debug_struct("OwnO0ScopedLoanLinkedArtifact")
            .field("byte_len", &self.bytes.len())
            .field("report", &self.report)
            .finish_non_exhaustive()
    }
}
impl<'proof> OwnO0ScopedLoanLinkedArtifact<'proof> {
    /// Immutable data only; no path or native-ready authority.
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }
    pub fn report(&self) -> &OwnO0ScopedLoanModelReport<'proof> {
        &self.report
    }
    pub fn route(&self) -> OwnO0ScopedObjectRoute {
        self.report.route()
    }
    /// Freshly reconstruct the exact source-bound caller, independently bind
    /// its linked image/startup/runtime and replay all admitted complete and
    /// typed exhausted histories. No relink; no decoded partial owner claim.
    pub fn check_binding(
        &self,
        proof: &PreparedScopedLoanMachineLayout<'_>,
        route: OwnO0ScopedObjectRoute,
    ) -> Result<(), OwnO0Error> {
        self.report.check_binding(proof, route)?;
        self.report_seal.check_binding(proof, route)?;
        if !std::ptr::eq(self.proof, proof)
            || !direct_exclusive(proof, route)
            || self.bytes.is_empty()
            || self.bytes != self.readback
            || self.runtime != self.original_runtime
            || !self.report.same_evidence(&self.report_seal)
        {
            return Err(OwnO0Error::BindingRejected(err(
                "retained proof, image, runtime or full loan report differs",
            )));
        }
        let abi = TypedResourceAbi::new(TypedProfile::Loan(proof))
            .map_err(OwnO0Error::BindingRejected)?;
        let candidate = Candidate::build(&abi).map_err(OwnO0Error::BindingRejected)?;
        candidate.check(&abi).map_err(OwnO0Error::BindingRejected)?;
        if candidate.object() != &*self.caller {
            return Err(OwnO0Error::BindingRejected(err(
                "retained original scoped caller differs",
            )));
        }
        let replay = observe_original(proof, &candidate, &self.runtime, &self.bytes, || {
            if self.bytes != self.readback {
                return Err(err("retained full bytes changed during replay"));
            }
            Ok(())
        })?;
        if !replay.same_evidence(&self.report) || !replay.same_evidence(&self.report_seal) {
            return Err(OwnO0Error::BindingRejected(err(
                "independently replayed exact loan histories differ",
            )));
        }
        Ok(())
    }
}

/// Produce the exact retained immutable image already accepted by the normal
/// finite report gate. A second independent observation is made of the same
/// held image, not a second link; final readback must agree and cleanup must
/// succeed. No user policy/path, fallback or generated process.
pub fn compile_experimental_own_scoped_loan_linked<'proof>(
    proof: &'proof PreparedScopedLoanMachineLayout<'proof>,
    route: OwnO0ScopedObjectRoute,
) -> Result<OwnO0ScopedLoanLinkedArtifact<'proof>, OwnO0Error> {
    let CheckedLoan {
        report,
        runtime,
        caller,
        held,
    } = checked_model_candidate(proof, route)?;
    let abi =
        TypedResourceAbi::new(TypedProfile::Loan(proof)).map_err(OwnO0Error::BindingRejected)?;
    let candidate = Candidate::build(&abi).map_err(OwnO0Error::BindingRejected)?;
    candidate.check(&abi).map_err(OwnO0Error::BindingRejected)?;
    if candidate.object() != caller.as_slice() {
        return Err(OwnO0Error::BindingRejected(err(
            "reconstructed original scoped caller differs",
        )));
    }
    let report_seal = observe_original(proof, &candidate, &runtime, &held.bytes, || held.check())?;
    if !report.same_evidence(&report_seal) {
        return Err(OwnO0Error::BindingRejected(err(
            "same held image loan replay differs",
        )));
    }
    let (bytes, readback) = held
        .readback_and_close_scoped()
        .map_err(OwnO0Error::BindingRejected)?;
    let runtime = runtime.into_boxed_slice();
    let artifact = OwnO0ScopedLoanLinkedArtifact {
        proof,
        caller: caller.into_boxed_slice(),
        original_runtime: runtime.clone(),
        runtime,
        bytes: bytes.into_boxed_slice(),
        readback: readback.into_boxed_slice(),
        report,
        report_seal,
    };
    artifact.check_binding(proof, route)?;
    Ok(artifact)
}

#[cfg(test)]
mod model_tests {
    use super::*;

    #[test]
    fn direct_exclusive_linked_artifact_rejects_paired_runtime_caller_and_full_history_mutations_no_launch()
     {
        use object_reader::{
            Object, ObjectSection, ObjectSymbol, SymbolKind, read::elf::ElfFile64,
        };
        let source =
            include_str!("../../../../examples/closed-typed-sequence/scoped-loan-status.rb")
                .replace("-321", "-315")
                .replace("173", "157");
        let module =
            rable_mir::owned_sequence::lower_module(&rable_syntax::parse(&source).unwrap())
                .unwrap();
        let verified = rable_logic::verify_sequence_module(&module).unwrap();
        let graph = rable_logic::prepare_scoped_loan_byte_graph(&verified).unwrap();
        let proof = rable_logic::prepare_scoped_loan_machine_layout(&graph).unwrap();
        let duplicate = rable_logic::prepare_scoped_loan_machine_layout(&graph).unwrap();
        let route = OwnO0ScopedObjectRoute::ScopedLoan;
        let mut a = compile_experimental_own_scoped_loan_linked(&proof, route).unwrap();
        let offset = |raw: &[u8], name: &str| {
            let elf = ElfFile64::<object_reader::Endianness>::parse(raw).unwrap();
            let sym = elf.symbols().find(|s| s.name() == Ok(name)).unwrap();
            let sec = elf.section_by_index(sym.section_index().unwrap()).unwrap();
            usize::try_from(sec.file_range().unwrap().0 + sym.address() - sec.address()).unwrap()
        };
        let state = {
            let elf = ElfFile64::<object_reader::Endianness>::parse(&*a.runtime).unwrap();
            elf.symbols()
                .find(|s| s.kind() == SymbolKind::Data && s.is_definition())
                .unwrap()
                .name()
                .unwrap()
                .to_owned()
        };
        let writer = offset(&a.runtime, "rable_buffer_write");
        a.runtime[writer] ^= 1;
        assert!(a.check_binding(&proof, route).is_err());
        a.original_runtime[writer] ^= 1;
        assert!(a.check_binding(&proof, route).is_err());
        a.runtime[writer] ^= 1;
        a.original_runtime[writer] ^= 1;
        let original_caller = offset(&a.caller, "rable_main");
        a.caller[original_caller] ^= 1;
        let caller = offset(a.bytes(), "rable_main");
        a.bytes[caller] ^= 1;
        a.readback[caller] ^= 1;
        assert!(a.check_binding(&proof, route).is_err());
        a.caller[original_caller] ^= 1;
        a.bytes[caller] ^= 1;
        a.readback[caller] ^= 1;
        for at in [
            caller,
            offset(a.bytes(), "_start") + 1,
            offset(a.bytes(), "rable_buffer_write"),
            offset(a.bytes(), &state) + 512,
        ] {
            a.bytes[at] ^= 1;
            a.readback[at] ^= 1;
            assert!(a.check_binding(&proof, route).is_err());
            a.bytes[at] ^= 1;
            a.readback[at] ^= 1;
        }
        // Both retained report identities may agree, but a separately
        // admitted proof cannot detach the original artifact.
        a.report.proof = &duplicate;
        a.report_seal.proof = &duplicate;
        assert!(a.check_binding(&proof, route).is_err());
        assert!(a.check_binding(&duplicate, route).is_err());
        a.report.proof = &proof;
        a.report_seal.proof = &proof;
        let mutate = |report: &mut OwnO0ScopedLoanModelReport<'_>, mutation: usize| {
            let history = report
                .histories
                .iter_mut()
                .find(|h| h.schedule == [A::Available])
                .unwrap();
            let OwnO0ScopedLoanOutcome::Returned(actual) = &mut history.outcome else {
                panic!("missing completed loan")
            };
            let end = &mut actual.loans[1];
            match mutation {
                0 => end.binding.owner ^= 1,
                1 => end.snapshot.bytes[0] ^= 1,
                2 => end.snapshot.capacity ^= 1,
                3 => end.edge.value ^= 1,
                4 => end.ordinary_events_before ^= 1,
                _ => actual.machine.elf.instructions ^= 1,
            }
            assert_eq!(actual.machine.elf.exit, 157);
        };
        for m in 0..6 {
            mutate(&mut a.report, m);
            assert!(a.check_binding(&proof, route).is_err());
            mutate(&mut a.report_seal, m);
            // Paired same-status evidence cannot substitute independently
            // replayed hidden loan identity or owner restoration.
            assert!(a.check_binding(&proof, route).is_err());
            mutate(&mut a.report, m);
            mutate(&mut a.report_seal, m);
        }
        for r in [&mut a.report, &mut a.report_seal] {
            let pending = r
                .histories
                .iter_mut()
                .find(|h| h.schedule.is_empty())
                .unwrap();
            let OwnO0ScopedLoanOutcome::Incomplete {
                consumed,
                diagnostic,
            } = &mut pending.outcome
            else {
                panic!("typed exhausted pending absent")
            };
            *consumed += 1;
            diagnostic.push_str(" changed");
        }
        assert!(a.check_binding(&proof, route).is_err());
        for r in [&mut a.report, &mut a.report_seal] {
            let pending = r
                .histories
                .iter_mut()
                .find(|h| h.schedule.is_empty())
                .unwrap();
            let OwnO0ScopedLoanOutcome::Incomplete {
                consumed,
                diagnostic,
            } = &mut pending.outcome
            else {
                panic!("typed exhausted pending absent")
            };
            *consumed -= 1;
            diagnostic.truncate(diagnostic.len() - " changed".len());
            pending.source.responses_consumed += 1;
        }
        assert!(a.check_binding(&proof, route).is_err());
        for r in [&mut a.report, &mut a.report_seal] {
            r.histories
                .iter_mut()
                .find(|h| h.schedule.is_empty())
                .unwrap()
                .source
                .responses_consumed -= 1;
            r.statuses.insert(99);
        }
        assert!(a.check_binding(&proof, route).is_err());
        a.report.statuses.remove(&99);
        a.report_seal.statuses.remove(&99);
        a.check_binding(&proof, route).unwrap();
    }

    #[test]
    fn direct_exclusive_actual_loan_identity_restoration_and_chronology_mutations_no_launch() {
        let source =
            include_str!("../../../../examples/closed-typed-sequence/scoped-loan-status.rb")
                .replace("-321", "-315")
                .replace("173", "157");
        let module =
            rable_mir::owned_sequence::lower_module(&rable_syntax::parse(&source).unwrap())
                .unwrap();
        let verified = rable_logic::verify_sequence_module(&module).unwrap();
        let graph = rable_logic::prepare_scoped_loan_byte_graph(&verified).unwrap();
        let proof = rable_logic::prepare_scoped_loan_machine_layout(&graph).unwrap();
        let report =
            validate_experimental_own_scoped_loan_model(&proof, OwnO0ScopedObjectRoute::ScopedLoan)
                .unwrap();
        let history = report
            .histories
            .iter()
            .find(|h| h.schedule == [A::Available])
            .unwrap();
        let OwnO0ScopedLoanOutcome::Returned(actual) = &history.outcome else {
            panic!("expected complete loan history")
        };
        let abi = TypedResourceAbi::new(TypedProfile::Loan(&proof)).unwrap();
        let candidate = Candidate::build(&abi).unwrap();
        let desc = single(&candidate, &proof).unwrap();
        compare_complete(&proof, &desc.plan, &history.source, actual, 157).unwrap();
        for mutation in 0..6 {
            let mut changed = (**actual).clone();
            let end = &mut changed.loans[1];
            match mutation {
                0 => end.binding.owner ^= 1,
                1 => end.snapshot.bytes[0] ^= 1,
                2 => end.snapshot.capacity += 1,
                3 => end.edge.value ^= 1,
                4 => end.ordinary_events_before += 1,
                _ => end.binding.helper.access = rable_semantics::ScopedMachineAccess::Shared,
            }
            assert_eq!(changed.machine.elf.exit, 157);
            assert!(compare_complete(&proof, &desc.plan, &history.source, &changed, 157).is_err());
        }
        // Missing schedule keeps exact source prefix; no complete decoder
        // result or restored owner is substituted for that classification.
        let pending = report
            .histories
            .iter()
            .find(|h| h.schedule.is_empty())
            .unwrap();
        assert!(matches!(
            pending.outcome,
            OwnO0ScopedLoanOutcome::Incomplete { consumed: 0, .. }
        ));
        assert!(exhausted(
            "resource fixture allocation schedule exhausted (inconclusive) at 0x123 (Syscall)"
        ));
        assert!(!exhausted("unsupported instruction at 0x123 (Syscall)"));
    }
}
