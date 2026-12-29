//! Explicit proof-bound direct exclusive scoped-loan linked model report.
//! Uses the original own caller and compiler-owned plain runtime; no fixture
//! whitelist, legacy emitter, bytes/path publication or generated process.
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

/// The same exact original typed caller and checked plain buffer runtime,
/// bounded to two frames/depth/activations, one direct exclusive loan call,
/// cap64 and at most one abstract growth response. No user-supplied policy,
/// external runtime, output path, linked-data return or native authority.
/// Every complete history must actually exercise and restore the lender.
pub fn validate_experimental_own_scoped_loan_model<'proof>(
    proof: &'proof PreparedScopedLoanMachineLayout<'proof>,
    route: OwnO0ScopedObjectRoute,
) -> Result<OwnO0ScopedLoanModelReport<'proof>, OwnO0Error> {
    if !direct_exclusive(proof, route) {
        return Err(OwnO0Error::RouteRejected(err(
            "outside exact direct exclusive single-lender profile",
        )));
    }
    let abi =
        TypedResourceAbi::new(TypedProfile::Loan(proof)).map_err(OwnO0Error::RouteRejected)?;
    let candidate = Candidate::build(&abi).map_err(OwnO0Error::RouteRejected)?;
    candidate.check(&abi).map_err(OwnO0Error::BindingRejected)?;
    let descriptor = single(&candidate, proof).map_err(OwnO0Error::BindingRejected)?;
    let runtime = crate::buffer_link::compile_buffer_runtime(false, false)
        .map_err(OwnO0Error::BindingRejected)?;
    candidate
        .validate_fixed_runtime(&runtime)
        .map_err(OwnO0Error::BindingRejected)?;
    let retained =
        Retained::link(candidate.object(), &runtime).map_err(OwnO0Error::BindingRejected)?;
    retained.check().map_err(OwnO0Error::BindingRejected)?;
    candidate
        .bind_linked_image(&retained.bytes)
        .map_err(OwnO0Error::BindingRejected)?;
    bind_startup(&retained.bytes).map_err(OwnO0Error::BindingRejected)?;
    let facts =
        bind_fixed_runtime(&runtime, &retained.bytes).map_err(OwnO0Error::BindingRejected)?;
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
        retained.check().map_err(OwnO0Error::BindingRejected)?;
        let actual = model_closed_scoped_typed_elf(
            &retained.bytes,
            FUEL,
            &descriptor.plan,
            &descriptor.helpers,
            &descriptor.edges,
            &schedule,
        );
        retained.check().map_err(OwnO0Error::BindingRejected)?;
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
    retained.check().map_err(OwnO0Error::BindingRejected)?;
    candidate
        .bind_linked_image(&retained.bytes)
        .map_err(OwnO0Error::BindingRejected)?;
    bind_startup(&retained.bytes).map_err(OwnO0Error::BindingRejected)?;
    if bind_fixed_runtime(&runtime, &retained.bytes).map_err(OwnO0Error::BindingRejected)? != facts
    {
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
    report.check_binding(proof, route)?;
    Ok(report)
}

#[cfg(test)]
mod model_tests {
    use super::*;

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
