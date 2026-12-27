//! Independent ordinary pure-continuation proof. It binds a symbolic input
//! domain to an actual resolved helper, not a file acquisition or host action.
use crate::{
    Finding, Verdict, VerifiedProgram, file_prefix_composite::VerifiedFilePrefixComposite, verify,
};
use rable_mir::{
    BinOp, BlockId, CheckId, ExprKind, Function, Place, Program, Statement, Terminator, Ty,
    pure_prefix_continuation::{
        MAX_APPLICATION_STATUS, PrefixContinuationEntries, PurePrefixContinuation,
    },
};
use rable_semantics::{Outcome, Value, execute};
use std::collections::{BTreeMap, BTreeSet};

const REFERENCE_FUEL: u64 = 100_000;

#[derive(Debug)]
pub enum PurePrefixContinuationError {
    Shape(String),
    Ordinary(Vec<Finding>),
}

/// The exact pure-only witness; the ordinary proof remains private. It grants
/// no authority to open/read a File, emit machine code or invoke a helper as
/// part of an effectful program. That requires a separate composed proof.
#[derive(Debug)]
pub struct VerifiedPurePrefixContinuation {
    plan: PurePrefixContinuation,
    ordinary: VerifiedProgram,
    findings: Vec<Finding>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ApplicationStatus(u8);
impl ApplicationStatus {
    pub fn value(self) -> u8 {
        self.0
    }
}

/// A disjoint numeric representation for a possible future composed outcome.
/// These are typed existing driver failure codes, not process-exit evidence
/// or a claim that any transport operation has taken place.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum TransportStatus {
    ReadError = 2,
    OpenDenied = 3,
    Oversize = 4,
    AllocationDenied = 5,
    InvalidPath = 6,
    CloseError = 7,
}
impl TransportStatus {
    pub const fn from_driver_code(code: u8) -> Option<Self> {
        match code {
            2 => Some(Self::ReadError),
            3 => Some(Self::OpenDenied),
            4 => Some(Self::Oversize),
            5 => Some(Self::AllocationDenied),
            6 => Some(Self::InvalidPath),
            7 => Some(Self::CloseError),
            _ => None,
        }
    }
    pub const fn tagged_code(self) -> u8 {
        128 + self as u8
    }
}
// All possible typed transport discriminants have fixed, distinct values in
// the high range. The application upper bound is instead discharged by the
// symbolic ordinary wrapper proof over the whole selected input domain.
const _: () = {
    assert!(
        TransportStatus::ReadError.tagged_code() == 130
            && TransportStatus::ReadError.tagged_code() > MAX_APPLICATION_STATUS
    );
    assert!(TransportStatus::OpenDenied.tagged_code() == 131);
    assert!(TransportStatus::Oversize.tagged_code() == 132);
    assert!(TransportStatus::AllocationDenied.tagged_code() == 133);
    assert!(TransportStatus::InvalidPath.tagged_code() == 134);
    assert!(TransportStatus::CloseError.tagged_code() == 135);
};

#[derive(Debug, PartialEq, Eq)]
pub enum PurePrefixReferenceError {
    Shape(String),
    Domain,
    Trapped(String),
    StepLimit,
    UnexpectedReturn,
}

/// Borrowed compiler-internal evidence for exactly one private scalar
/// wrapper and the actual selected ordinary helper of a sealed composite.
/// No ordinary VerifiedProgram, public object selector, host operation, or
/// executable authority can be obtained from this view.
#[derive(Debug)]
pub struct PrivatePrefixAbi<'a> {
    proof: &'a VerifiedPurePrefixContinuation,
    entries: PrefixContinuationEntries<'a>,
    wrapper_index: usize,
    helper_index: usize,
    reachable: BTreeSet<&'a str>,
}

impl<'a> PrivatePrefixAbi<'a> {
    pub fn program(&self) -> &'a Program {
        self.proof.plan.projection()
    }
    pub fn entries(&self) -> PrefixContinuationEntries<'a> {
        self.entries
    }
    pub fn wrapper_index(&self) -> usize {
        self.wrapper_index
    }
    pub fn helper_index(&self) -> usize {
        self.helper_index
    }
    pub fn limit(&self) -> u64 {
        self.proof.plan.limit()
    }
    // These are exact ordinary proof predicates, restricted to the bound
    // wrapper's closed call graph; neither a token nor a public root choice.
    pub fn check_proved(&self, function: &str, check: CheckId) -> bool {
        self.reachable.contains(function) && self.proof.ordinary.check_proved(function, check)
    }
    pub fn block_unreachable(&self, function: &str, block: BlockId) -> bool {
        self.reachable.contains(function) && self.proof.ordinary.block_unreachable(function, block)
    }
}

fn scalar_signature(f: &Function) -> bool {
    f.verified
        && f.total
        && f.ret == Ty::U8
        && f.params.len() == 3
        && f.params.iter().enumerate().all(|(i, id)| {
            !f.params[..i].contains(id)
                && f.locals
                    .get(*id)
                    .is_some_and(|l| !l.mutable && l.ty == Ty::U64)
        })
}

// Independently bind the compiler-generated wrapper's actual typed MIR.
// Its domain is the acquired extent only, with arbitrary lo/hi. The
// prospective caller must enforce this private precondition; the public
// freestanding entry rules are intentionally not weakened.
fn bind_wrapper(wrapper: &Function, helper: &Function, limit: u64) -> Result<(), String> {
    if limit > 16
        || !scalar_signature(wrapper)
        || !scalar_signature(helper)
        || wrapper.name != "__rable_prefix_continuation"
        || helper.name != "analyze"
        || wrapper.name == helper.name
    {
        return Err("private prefix ABI signature/identity differs".into());
    }
    let used = wrapper.params[2];
    let [requires] = wrapper.requires.as_slice() else {
        return Err("private prefix ABI needs exactly one domain precondition".into());
    };
    if requires.ty != Ty::Bool
        || !matches!(&requires.kind,
        ExprKind::Binary(BinOp::Le,left,right) if left.ty == Ty::U64 && right.ty == Ty::U64
            && left.kind == ExprKind::Local(used) && right.kind == ExprKind::Int(i128::from(limit)))
    {
        return Err("private prefix ABI domain is not exact used <= N".into());
    }
    let [ensures] = wrapper.ensures.as_slice() else {
        return Err("private prefix ABI needs exact application result bound".into());
    };
    if ensures.ty != Ty::Bool
        || !matches!(&ensures.kind,
        ExprKind::Binary(BinOp::Le,left,right) if left.ty == Ty::U8 && right.ty == Ty::U8
            && left.kind == ExprKind::Result && right.kind == ExprKind::Int(i128::from(MAX_APPLICATION_STATUS)))
    {
        return Err("private prefix ABI application range differs".into());
    }
    // The existing ordinary lowerer materializes all three by-value
    // actuals in order into distinct immutable u64 locals and returns the
    // exact selected call's u8 result. Do not select an arbitrary ordinary
    // function with a matching ABI or depend on a caller-supplied result.
    let [body] = wrapper.blocks.as_slice() else {
        return Err("private prefix ABI wrapper graph differs".into());
    };
    if wrapper.entry != 0
        || !body.invariants.is_empty()
        || body.decreases.is_some()
        || wrapper.locals.len() != 7
        || body.statements.len() != 4
    {
        return Err("private prefix ABI wrapper statement shape differs".into());
    }
    let mut bound = wrapper.params.clone();
    let mut args = Vec::new();
    for (&parameter, statement) in wrapper.params.iter().zip(&body.statements[..3]) {
        let Statement::Assign {
            place: Place::Local(local),
            value,
        } = statement
        else {
            return Err("private prefix ABI actual lane is not an immutable scalar copy".into());
        };
        if bound.contains(local)
            || value.ty != Ty::U64
            || value.kind != ExprKind::Local(parameter)
            || wrapper
                .locals
                .get(*local)
                .is_none_or(|l| l.mutable || l.ty != Ty::U64)
        {
            return Err("private prefix ABI lane order or local identity differs".into());
        }
        bound.push(*local);
        args.push(*local);
    }
    let Statement::Call {
        dest,
        function,
        args: actual,
    } = &body.statements[3]
    else {
        return Err("private prefix ABI missing exact helper call".into());
    };
    if function != &helper.name
        || bound.contains(dest)
        || wrapper
            .locals
            .get(*dest)
            .is_none_or(|l| l.mutable || l.ty != Ty::U8)
        || actual.len() != args.len()
        || !actual
            .iter()
            .zip(&args)
            .all(|(e, id)| e.ty == Ty::U64 && e.kind == ExprKind::Local(*id))
        || !matches!(&body.terminator, Terminator::Return(e) if e.ty == Ty::U8 && e.kind == ExprKind::Local(*dest))
    {
        return Err("private prefix ABI call identity/ordered words/result differs".into());
    }
    Ok(())
}

fn bind_private_view(
    proof: &VerifiedPurePrefixContinuation,
) -> Result<PrivatePrefixAbi<'_>, String> {
    let entries = proof.plan.checked_entries()?;
    let graph = proof.plan.projection();
    if proof.ordinary.program() != graph
        || graph.functions.len() != 2
        || proof.findings.iter().any(|f| f.verdict != Verdict::Proved)
        || graph.functions.iter().any(|f| {
            !proof
                .findings
                .iter()
                .any(|finding| finding.function == f.name)
        })
    {
        return Err("private prefix ABI lacks exact complete ordinary proof".into());
    }
    bind_wrapper(entries.wrapper, entries.helper, proof.plan.limit())?;
    let names = graph
        .functions
        .iter()
        .enumerate()
        .map(|(i, f)| (f.name.as_str(), i))
        .collect::<BTreeMap<_, _>>();
    if names.len() != graph.functions.len() {
        return Err("duplicate private prefix ABI function identity".into());
    }
    let index = |f: &Function| -> Result<usize, String> {
        let i = *names
            .get(f.name.as_str())
            .ok_or("missing private prefix ABI function")?;
        if graph.functions.get(i) != Some(f) {
            return Err("private prefix ABI function differs from its proved entry".into());
        }
        Ok(i)
    };
    let wrapper_index = index(entries.wrapper)?;
    let helper_index = index(entries.helper)?;
    if helper_index == wrapper_index {
        return Err("private prefix ABI helper/wrapper alias".into());
    }
    // The initial standalone profile has only these two exact roots. No
    // unknown/recursive additional callee, or another verified program,
    // belongs to the private reachable closure.
    if entries
        .helper
        .blocks
        .iter()
        .flat_map(|b| &b.statements)
        .any(|s| matches!(s, Statement::Call { .. }))
    {
        return Err("private prefix ABI helper has unsupported further call".into());
    }
    let reachable = [entries.wrapper.name.as_str(), entries.helper.name.as_str()]
        .into_iter()
        .collect();
    Ok(PrivatePrefixAbi {
        proof,
        entries,
        wrapper_index,
        helper_index,
        reachable,
    })
}

/// The only production constructor receives the already sealed whole
/// composition, not an ordinary proof or separated caller-selected tokens.
pub(crate) fn private_abi_for_composite(
    composite: &VerifiedFilePrefixComposite,
) -> Result<PrivatePrefixAbi<'_>, String> {
    let source = composite.source();
    source
        .recheck()
        .map_err(|why| format!("private prefix ABI source reconstruction: {why:?}"))?;
    let acquisition = composite.acquisition().plan();
    let proof = composite.continuation();
    if acquisition != source.acquisition().plan()
        || proof.plan() != source.continuation()
        || acquisition.limit != proof.plan.limit()
        || proof.plan.entry_name() != "analyze"
        || composite.acquisition().max_read_requests() != acquisition.limit + 1
    {
        return Err("private prefix ABI source partitions or domain differ".into());
    }
    bind_private_view(proof)
}
impl VerifiedPurePrefixContinuation {
    pub fn plan(&self) -> &PurePrefixContinuation {
        &self.plan
    }
    pub fn findings(&self) -> &[Finding] {
        &self.findings
    }

    /// Pure reference computation for explicitly supplied words only. These
    /// values are not authenticated File snapshots. No external operation or
    /// publication is authorized by interpreting this ordinary function.
    pub fn interpret_words(
        &self,
        lo: u64,
        hi: u64,
        used: u64,
    ) -> Result<ApplicationStatus, PurePrefixReferenceError> {
        let entries = self
            .plan
            .checked_entries()
            .map_err(PurePrefixReferenceError::Shape)?;
        if self.ordinary.program() != self.plan.projection() {
            return Err(PurePrefixReferenceError::Shape(
                "ordinary proof graph differs from exact continuation".into(),
            ));
        }
        if used > self.plan.limit() {
            return Err(PurePrefixReferenceError::Domain);
        }
        let input = [Value::U64(lo), Value::U64(hi), Value::U64(used)];
        match execute(
            self.plan.projection(),
            &entries.wrapper.name,
            &input,
            REFERENCE_FUEL,
        ) {
            Outcome::Returned(Value::U8(value)) if value <= MAX_APPLICATION_STATUS => {
                Ok(ApplicationStatus(value))
            }
            Outcome::Returned(_) => Err(PurePrefixReferenceError::UnexpectedReturn),
            Outcome::Trapped(reason) => Err(PurePrefixReferenceError::Trapped(reason)),
            Outcome::StepLimit => Err(PurePrefixReferenceError::StepLimit),
        }
    }
}

/// Verify the actual resolved ordinary graph and wrapper. The wrapper's only
/// requires is used<=N, not the helper's preconditions; the call obligation
/// must be proved for every word pair and every used in that domain. Its
/// ensures establishes result<=127, not a finite observed result set.
pub fn verify_pure_prefix_continuation(
    plan: &PurePrefixContinuation,
) -> Result<VerifiedPurePrefixContinuation, PurePrefixContinuationError> {
    let entries = plan
        .checked_entries()
        .map_err(PurePrefixContinuationError::Shape)?;
    let report = verify(plan.projection());
    if !report
        .findings
        .iter()
        .all(|finding| finding.verdict == Verdict::Proved)
        || ![&entries.helper.name, &entries.wrapper.name]
            .iter()
            .all(|name| {
                report
                    .findings
                    .iter()
                    .any(|finding| &finding.function == *name)
            })
        || !plan.projection().functions.iter().all(|f| {
            report
                .findings
                .iter()
                .any(|finding| finding.function == f.name)
        })
    {
        return Err(PurePrefixContinuationError::Ordinary(report.findings));
    }
    let Some(ordinary) = report.verified else {
        return Err(PurePrefixContinuationError::Ordinary(report.findings));
    };
    if ordinary.program() != plan.projection() {
        return Err(PurePrefixContinuationError::Shape(
            "proof does not own the exact resolved prefix continuation graph".into(),
        ));
    }
    Ok(VerifiedPurePrefixContinuation {
        plan: plan.clone(),
        ordinary,
        findings: report.findings,
    })
}

#[cfg(test)]
mod private_abi_tests {
    use super::*;
    use rable_mir::{RawModuleUnit, pure_prefix_continuation::lower_project};

    fn ordinary(value: u8) -> VerifiedPurePrefixContinuation {
        let source = format!(
            "#[verified] #[total] fn analyze(w:u64,x:u64,n:u64)->u8 requires{{n<=16}} ensures{{result<=127}} {{assert(n<=16);return {value};}}"
        );
        let plan = lower_project(
            vec![RawModuleUnit {
                path: vec![],
                offset: 0,
                file: rable_syntax::parse_project_module(&source).unwrap(),
            }],
            "analyze",
            16,
        )
        .unwrap();
        verify_pure_prefix_continuation(&plan).unwrap()
    }

    #[test]
    fn direct_private_wrapper_binding_rejects_changed_domain_order_identity_and_return() {
        let proof = ordinary(42);
        let entries = proof.plan.checked_entries().unwrap();
        bind_wrapper(entries.wrapper, entries.helper, 16).unwrap();
        assert!(bind_wrapper(entries.wrapper, entries.helper, 15).is_err());
        let mut bad = entries.wrapper.clone();
        bad.requires.clear();
        assert!(bind_wrapper(&bad, entries.helper, 16).is_err());
        let mut bad = entries.wrapper.clone();
        bad.ensures.clear();
        assert!(bind_wrapper(&bad, entries.helper, 16).is_err());
        let mut bad = entries.wrapper.clone();
        bad.params.swap(0, 1);
        assert!(bind_wrapper(&bad, entries.helper, 16).is_err());
        let mut bad = entries.wrapper.clone();
        let Statement::Call { args, .. } = &mut bad.blocks[0].statements[3] else {
            panic!("expected direct materialized wrapper call")
        };
        args.swap(0, 1);
        assert!(bind_wrapper(&bad, entries.helper, 16).is_err());
        let Statement::Call { function, .. } = &mut bad.blocks[0].statements[3] else {
            unreachable!()
        };
        *function = "other".into();
        assert!(bind_wrapper(&bad, entries.helper, 16).is_err());
        let mut bad = entries.wrapper.clone();
        bad.blocks[0].terminator = Terminator::Unreachable;
        assert!(bind_wrapper(&bad, entries.helper, 16).is_err());
    }

    #[test]
    fn borrowed_view_rejects_other_ordinary_proof_or_missing_findings() {
        let mut proof = ordinary(42);
        let view = bind_private_view(&proof).unwrap();
        assert_eq!(view.entries().helper.name, "analyze");
        assert_eq!(view.limit(), 16);
        assert!(!view.check_proved("unknown", 0));
        assert!(!view.block_unreachable("unknown", 0));
        proof.ordinary = ordinary(43).ordinary;
        assert!(bind_private_view(&proof).is_err());
        let mut proof = ordinary(42);
        proof.findings.retain(|f| f.function != "analyze");
        assert!(bind_private_view(&proof).is_err());
    }
}
