//! Full-domain, diagnostic image of an ordinary verified pure byte function.
//! The table is built by execution, then *checked* by a fresh universal MIR
//! caller before being returned. It grants no additional admission.

use crate::finite_byte_relation::signature;
use crate::{Finding, Verdict, VerifiedProgram, verify};
use rable_mir::{BasicBlock, BinOp, Expr, ExprKind, Function, Local, Statement, Terminator, Ty};
use rable_semantics::{Outcome, Value, execute};

const WITNESS: &str = "__rable_finite_byte_image";
const FUEL_PER_INPUT: u64 = 100_000;

#[derive(Clone, Debug)]
pub enum FiniteByteImageError {
    MissingFunction,
    InvalidSignature,
    WitnessNameCollision,
    EvaluationInconclusive { input: u8, outcome: Outcome },
    ProofInconclusive(Vec<Finding>),
    ProofRefuted(Vec<Finding>),
}

fn byte(kind: ExprKind) -> Expr {
    Expr { ty: Ty::U8, kind }
}

fn boolean(op: BinOp, lhs: Expr, rhs: Expr) -> Expr {
    Expr {
        ty: Ty::Bool,
        kind: ExprKind::Binary(op, Box::new(lhs), Box::new(rhs)),
    }
}

// Balanced disjunction of (input == k && result == image[k]). No numeric
// extrapolation or unconstrained fallback case. All indices fit u8 because
// the only caller supplies exactly the 256 entries starting at index zero.
fn member(offset: usize, rows: &[u8]) -> Expr {
    if let [value] = rows {
        let literal = |n: u8| byte(ExprKind::Int(i128::from(n)));
        let index = u8::try_from(offset).expect("index in byte image");
        return boolean(
            BinOp::And,
            boolean(BinOp::Eq, byte(ExprKind::Local(0)), literal(index)),
            boolean(BinOp::Eq, byte(ExprKind::Result), literal(*value)),
        );
    }
    let mid = rows.len() / 2;
    boolean(
        BinOp::Or,
        member(offset, &rows[..mid]),
        member(offset + mid, &rows[mid..]),
    )
}

fn witness(target: &str, rows: &[u8; 256]) -> Function {
    Function {
        name: WITNESS.into(),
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
        ],
        params: vec![0],
        ret: Ty::U8,
        entry: 0,
        blocks: vec![BasicBlock {
            statements: vec![Statement::Call {
                dest: 1,
                function: target.into(),
                args: vec![byte(ExprKind::Local(0))],
            }],
            terminator: Terminator::Return(byte(ExprKind::Local(1))),
            invariants: vec![],
            decreases: None,
        }],
        requires: vec![],
        ensures: vec![member(0, rows)],
        total: true,
        verified: true,
    }
}

fn prove_candidate(
    verified: &VerifiedProgram,
    target: &str,
    rows: &[u8; 256],
) -> Result<(), FiniteByteImageError> {
    let mut graph = verified.program().clone();
    graph.functions.push(witness(target, rows));
    let report = verify(&graph);
    if report
        .findings
        .iter()
        .any(|f| f.verdict == Verdict::Refuted)
    {
        return Err(FiniteByteImageError::ProofRefuted(report.findings));
    }
    if report.verified.is_none()
        || !report.findings.iter().all(|f| f.verdict == Verdict::Proved)
        || ![target, WITNESS].iter().all(|&name| {
            report
                .findings
                .iter()
                .any(|f| f.function == name && f.verdict == Verdict::Proved)
        })
    {
        return Err(FiniteByteImageError::ProofInconclusive(report.findings));
    }
    Ok(())
}

/// Compute and prove f(x) for *every* byte x on the actual admitted graph.
/// Requires an explicitly verified, total u8 -> u8 function with immutable
/// input and no precondition other than literal true. A successful evaluation
/// on all inputs is insufficient: ordinary modular verification must also
/// prove the exact candidate relation without strengthening the callee contract.
///
/// Evaluation uses 100,000 interpreter fuel units per byte. A trap, fuel
/// limit, or non-byte return yields no table. The usual verifier and solver
/// budgets apply unchanged.
///
/// Returned bytes are plain diagnostic data, never an executable certificate
/// or substitute for checking a consumer against its own exact program.
pub fn check_finite_byte_image(
    verified: &VerifiedProgram,
    target: &str,
) -> Result<[u8; 256], FiniteByteImageError> {
    let program = verified.program();
    if program.functions.iter().any(|f| f.name == WITNESS) {
        return Err(FiniteByteImageError::WitnessNameCollision);
    }
    let entry = program
        .functions
        .iter()
        .find(|f| f.name == target)
        .ok_or(FiniteByteImageError::MissingFunction)?;
    if !signature(entry, 1, Ty::U8) {
        return Err(FiniteByteImageError::InvalidSignature);
    }
    let mut rows = [0; 256];
    for input in u8::MIN..=u8::MAX {
        match execute(program, target, &[Value::U8(input)], FUEL_PER_INPUT) {
            Outcome::Returned(Value::U8(result)) => rows[usize::from(input)] = result,
            outcome => return Err(FiniteByteImageError::EvaluationInconclusive { input, outcome }),
        }
    }
    prove_candidate(verified, target, &rows)?;
    Ok(rows)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn admitted(source: &str) -> VerifiedProgram {
        let mir = rable_mir::lower(&rable_syntax::parse(source).unwrap()).unwrap();
        let report = verify(&mir);
        report
            .verified
            .unwrap_or_else(|| panic!("{:?}", report.findings))
    }

    const UPPER: &str = include_str!("../../../library/ascii_case.rb");

    #[test]
    fn exact_graph_for_all_bytes_preserves_the_original_program() {
        let p = admitted(UPPER);
        let before = p.program().clone();
        let rows = check_finite_byte_image(&p, "uppercase_ascii").unwrap();
        assert_eq!(
            rows,
            std::array::from_fn(|i| (i as u8).to_ascii_uppercase())
        );
        assert_eq!(before, *p.program());
    }

    #[test]
    fn a_single_wrong_final_row_refutes_the_universal_relation() {
        let p = admitted(UPPER);
        let mut rows = std::array::from_fn(|i| (i as u8).to_ascii_uppercase());
        rows[255] = 0;
        let Err(FiniteByteImageError::ProofRefuted(findings)) =
            prove_candidate(&p, "uppercase_ascii", &rows)
        else {
            panic!("expected a replayed counterexample");
        };
        assert!(findings.iter().any(|f| {
            f.function == WITNESS
                && f.verdict == Verdict::Refuted
                && f.counterexample
                    .iter()
                    .any(|(name, val)| name == "input" && val == "255")
        }));
    }

    #[test]
    fn successful_evaluation_is_not_proof_from_a_weak_contract() {
        let p = admitted("#[verified] #[total] fn echo(x:u8)->u8 ensures{true}{return x;}");
        assert!(matches!(check_finite_byte_image(&p, "echo"),
            Err(FiniteByteImageError::ProofInconclusive(findings)) if
            findings.iter().any(|f| f.function == WITNESS && f.verdict == Verdict::Unknown)));
    }

    #[test]
    fn restrictions_and_name_collision_do_not_narrow_the_domain() {
        let p = admitted("#[verified] #[total] fn partial(x:u8)->u8 requires{x<255}{return x;}");
        assert!(matches!(
            check_finite_byte_image(&p, "partial"),
            Err(FiniteByteImageError::InvalidSignature)
        ));
        assert!(matches!(
            check_finite_byte_image(&p, "missing"),
            Err(FiniteByteImageError::MissingFunction)
        ));
        let p = admitted(&format!("{UPPER}\nfn {WITNESS}()->u8{{return 9;}}"));
        assert!(matches!(
            check_finite_byte_image(&p, "uppercase_ascii"),
            Err(FiniteByteImageError::WitnessNameCollision)
        ));
    }
}
