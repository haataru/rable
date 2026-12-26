//! Diagnostic composition of two already admitted ordinary pure functions.
//! No finite table, effect observation, or new admission token is accepted
//! or returned. The existing ordinary verifier checks a new caller over
//! the actual, unchanged callee graphs.
use crate::{Finding, Verdict, VerifiedProgram, verify};
use rable_mir::{BasicBlock, Expr, ExprKind, Function, Local, Statement, Terminator, Ty};

const RELATION_NAME: &str = "__rable_finite_byte_relation";

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FiniteByteRelationError {
    MissingFunction { name: String },
    InvalidImplementation { name: String },
    InvalidObservation { name: String },
    RelationNameCollision,
}

/// Diagnostic evidence only. This is not a proof certificate, a new
/// VerifiedProgram, an effect admission token, or native admission.
#[derive(Clone, Debug)]
pub struct FiniteByteRelationReport {
    pub implementation: String,
    pub observation: String,
    pub relation_function: String,
    pub verdict: Verdict,
    pub findings: Vec<Finding>,
}

pub(super) fn signature(function: &Function, arity: usize, ret: Ty) -> bool {
    function.verified
        && function.total
        && function.ret == ret
        && function.params.len() == arity
        && function.params.iter().enumerate().all(|(index, id)| {
            !function.params[..index].contains(id)
                && function
                    .locals
                    .get(*id)
                    .is_some_and(|local| local.ty == Ty::U8 && !local.mutable)
        })
        && function
            .requires
            .iter()
            .all(|p| p.ty == Ty::Bool && p.kind == ExprKind::Bool(true))
}

fn local(id: usize, ty: Ty) -> Expr {
    Expr {
        ty,
        kind: ExprKind::Local(id),
    }
}

fn relation(implementation: &str, observation: &str) -> Function {
    Function {
        name: RELATION_NAME.to_owned(),
        locals: vec![
            Local {
                name: "input".into(),
                ty: Ty::U8,
                mutable: false,
            },
            Local {
                name: "output".into(),
                ty: Ty::U8,
                mutable: true,
            },
            Local {
                name: "accepted".into(),
                ty: Ty::Bool,
                mutable: true,
            },
        ],
        params: vec![0],
        ret: Ty::Bool,
        entry: 0,
        blocks: vec![BasicBlock {
            statements: vec![
                Statement::Call {
                    dest: 1,
                    function: implementation.to_owned(),
                    args: vec![local(0, Ty::U8)],
                },
                Statement::Call {
                    dest: 2,
                    function: observation.to_owned(),
                    args: vec![local(0, Ty::U8), local(1, Ty::U8)],
                },
            ],
            terminator: Terminator::Return(local(2, Ty::Bool)),
            invariants: vec![],
            decreases: None,
        }],
        requires: vec![],
        ensures: vec![Expr {
            ty: Ty::Bool,
            kind: ExprKind::Result,
        }],
        total: true,
        verified: true,
    }
}

/// Prove that observation(x, implementation(x)) holds for every u8 x.
///
/// Both names designate exact functions already admitted in the supplied
/// ordinary program. The implementation must be an explicitly verified
/// total u8 -> u8 function; the observation must be an explicitly verified
/// total (u8, u8) -> bool predicate. Parameters must be immutable and both
/// preconditions absent or literal true. The observation specifies a pure
/// mathematical relation, not an actual I/O event or a claim that the
/// predicate describes the intended external behavior.
///
/// A fresh ordinary caller, with no preconditions and no self calls, is
/// appended to a clone of the actual program. Ordinary verification checks
/// the complete graph again. This returns only its verdict and findings;
/// neither the new program nor its admission token leaves this function.
/// The original VerifiedProgram is unmodified.
pub fn check_finite_byte_relation(
    verified: &VerifiedProgram,
    implementation: &str,
    observation: &str,
) -> Result<FiniteByteRelationReport, FiniteByteRelationError> {
    let program = verified.program();
    if program.functions.iter().any(|f| f.name == RELATION_NAME) {
        return Err(FiniteByteRelationError::RelationNameCollision);
    }
    let get = |name: &str| {
        program
            .functions
            .iter()
            .find(|f| f.name == name)
            .ok_or_else(|| FiniteByteRelationError::MissingFunction {
                name: name.to_owned(),
            })
    };
    if !signature(get(implementation)?, 1, Ty::U8) {
        return Err(FiniteByteRelationError::InvalidImplementation {
            name: implementation.to_owned(),
        });
    }
    if !signature(get(observation)?, 2, Ty::Bool) {
        return Err(FiniteByteRelationError::InvalidObservation {
            name: observation.to_owned(),
        });
    }

    let mut composed = program.clone();
    composed
        .functions
        .push(relation(implementation, observation));
    let report = verify(&composed);
    let all_selected_proved = [implementation, observation, RELATION_NAME]
        .iter()
        .all(|&name| {
            report
                .findings
                .iter()
                .any(|f| f.function == name && f.verdict == Verdict::Proved)
        });
    let verdict = if report
        .findings
        .iter()
        .any(|f| f.verdict == Verdict::Refuted)
    {
        Verdict::Refuted
    } else if report.verified.is_some()
        && all_selected_proved
        && report.findings.iter().all(|f| f.verdict == Verdict::Proved)
    {
        Verdict::Proved
    } else {
        Verdict::Unknown
    };
    Ok(FiniteByteRelationReport {
        implementation: implementation.to_owned(),
        observation: observation.to_owned(),
        relation_function: RELATION_NAME.to_owned(),
        verdict,
        findings: report.findings,
    })
}
