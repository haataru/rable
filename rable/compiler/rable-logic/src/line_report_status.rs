//! Additional pure status-separation proof for a possible future bounded
//! report write. No output operation or executable admission is added.
use crate::{
    Finding, LineOutputAbiError, LineOutputAbiProof, LineOutputFieldError, LineOutputProof,
    Verdict, VerifiedProgram, prepare_line_output_abi, prove_line_output_fields, verify,
};
use rable_mir::{BinOp, Expr, ExprKind, Program, Ty};

/// Reserved only in this distinct proof profile. Other pure line output
/// observations may legitimately return every u8, including 255.
pub const REPORT_WRITE_FAILED: u8 = 255;

#[derive(Debug)]
pub enum LineReportStatusError {
    Fields(LineOutputFieldError),
    Abi(LineOutputAbiError),
    Shape(String),
    Status(Vec<Finding>),
}

#[derive(Debug)]
pub struct LineReportStatusProof {
    source: LineOutputProof,
    abi: LineOutputAbiProof,
    status: VerifiedProgram,
}

fn cmp(op: BinOp, a: Expr, b: Expr) -> Expr {
    Expr {
        ty: Ty::Bool,
        kind: ExprKind::Binary(op, Box::new(a), Box::new(b)),
    }
}

fn num(ty: Ty, n: u8) -> Expr {
    Expr {
        ty,
        kind: ExprKind::Int(n.into()),
    }
}

fn result(ty: Ty) -> Expr {
    Expr {
        ty,
        kind: ExprKind::Result,
    }
}

fn local(ty: Ty, id: usize) -> Expr {
    Expr {
        ty,
        kind: ExprKind::Local(id),
    }
}

fn not(e: Expr) -> Expr {
    Expr {
        ty: Ty::Bool,
        kind: ExprKind::Unary(rable_mir::UnOp::Not, Box::new(e)),
    }
}

fn not_failure(e: Expr) -> Expr {
    let literal = num(e.ty.clone(), REPORT_WRITE_FAILED);
    cmp(BinOp::Ne, e, literal)
}

fn bounded_graph(source: &LineOutputProof, abi: &LineOutputAbiProof) -> Result<Program, String> {
    let ordinary = abi.checked_ordinary()?;
    // Reconstruct the exact field projection from the original checked
    // aggregate. A different original proof, even with an equal status range
    // or the same function names, cannot be paired with this ABI proof.
    let fields = rable_mir::line_output_fields::prepare(source.plan())?;
    if abi.plan().source() != &fields {
        return Err("line report status source and field ABI graph differ".into());
    }
    let aggregate = source.plan().checked_entry()?;
    let field = fields.checked_entry()?;
    let entry = abi.plan().checked_entry()?;
    let graph = ordinary.program();
    if graph.functions.get(source.plan().entry_index()) != Some(aggregate)
        || field.params != [0, 1, 2, 3, 4]
        || entry.params != [0, 1, 2, 3, 4, 5]
        || field.ret != Ty::U64
        || entry.ret != Ty::U64
    {
        return Err("line report status identities or signature mismatch".into());
    }
    let field_index = graph
        .functions
        .iter()
        .position(|f| f == field)
        .ok_or("missing exact line report field entry")?;
    let entry_index = graph
        .functions
        .iter()
        .position(|f| f == entry)
        .ok_or("missing exact line report ABI entry")?;
    if [field_index, entry_index].contains(&source.plan().entry_index())
        || field_index == entry_index
    {
        return Err("line report status identities overlap".into());
    }
    // Existing checked field and ABI plans are deterministic and use equal
    // parameter IDs for their common five inputs. The domain expression is
    // exactly the field's complete existing precondition, not an added
    // assumption or a sampled schedule.
    let domain = field
        .requires
        .iter()
        .cloned()
        .reduce(|a, b| cmp(BinOp::And, a, b))
        .ok_or("missing exact field domain")?;
    let not_status = cmp(BinOp::Ne, local(Ty::U8, 4), num(Ty::U8, 3));
    let field_nonfailure = cmp(BinOp::Or, not_status.clone(), not_failure(result(Ty::U64)));
    let abi_nonfailure = cmp(
        BinOp::Or,
        cmp(BinOp::Or, local(Ty::Bool, 5), not(domain)),
        field_nonfailure.clone(),
    );
    let aggregate_nonfailure = not_failure(Expr {
        ty: Ty::U8,
        kind: ExprKind::Field(Box::new(result(aggregate.ret.clone())), 3),
    });

    // Modify only the mathematical postconditions in a separate graph.
    // Verifying that entire graph establishes the original status property
    // and its propagation through exact selector and ABI calls.
    let mut strengthened = graph.clone();
    strengthened.functions[source.plan().entry_index()]
        .ensures
        .push(aggregate_nonfailure);
    strengthened.functions[field_index]
        .ensures
        .push(field_nonfailure);
    strengthened.functions[entry_index]
        .ensures
        .push(abi_nonfailure);
    Ok(strengthened)
}

impl LineReportStatusProof {
    pub fn source(&self) -> &LineOutputProof {
        &self.source
    }
    pub fn abi(&self) -> &LineOutputAbiProof {
        &self.abi
    }

    /// The status proof is bound to the exact original pure graph for its
    /// entire domain. Return only the already verified ordinary scalar graph;
    /// neither token describes an actual write or an effectful executable.
    pub fn checked_ordinary(&self) -> Result<&VerifiedProgram, String> {
        let ordinary = self.abi.checked_ordinary()?;
        if self.status.program() != &bounded_graph(&self.source, &self.abi)? {
            return Err(
                "line report status proof is not bound to exact source and ABI graph".into(),
            );
        }
        Ok(ordinary)
    }
}

pub fn prove_line_report_status(
    source: LineOutputProof,
) -> Result<LineReportStatusProof, LineReportStatusError> {
    let fields = prove_line_output_fields(&source).map_err(LineReportStatusError::Fields)?;
    let abi = prepare_line_output_abi(&fields).map_err(LineReportStatusError::Abi)?;
    let graph = bounded_graph(&source, &abi).map_err(LineReportStatusError::Shape)?;
    let report = verify(&graph);
    if !report
        .findings
        .iter()
        .all(|finding| finding.verdict == Verdict::Proved)
        || !report
            .findings
            .iter()
            .any(|finding| finding.function == "main")
    {
        return Err(LineReportStatusError::Status(report.findings));
    }
    let status = report
        .verified
        .ok_or(LineReportStatusError::Status(report.findings))?;
    let proof = LineReportStatusProof {
        source,
        abi,
        status,
    };
    proof
        .checked_ordinary()
        .map_err(LineReportStatusError::Shape)?;
    Ok(proof)
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_mir::RawModuleUnit;

    fn source(value: &str, extra: &str) -> LineOutputProof {
        let text = format!(
            r#"
            struct Output {{lo:u64, hi:u64, used:u64, status:u8}}
            #[verified] fn main()->Output effects[Io] ensures{{true}} {{
                let mut a:u64=0; let mut b:u64=0; let mut c:u64=0;
                let k:u8=io_read_line16(&mut a,&mut b,&mut c);
                return new Output {{lo:a, hi:b, used:c, status:{value}}};
            }}
            {extra}
        "#
        );
        let source = rable_mir::pure_line_output::lower_project(vec![RawModuleUnit {
            path: vec![],
            offset: 0,
            file: rable_syntax::parse_project_module(&text).unwrap(),
        }])
        .unwrap();
        crate::verify_pure_line_output(&source).unwrap()
    }

    #[test]
    fn zero_is_valid_status_and_failure_code_is_not_data_in_this_profile() {
        let mut proof = prove_line_report_status(source("0", "")).unwrap();
        assert!(proof.checked_ordinary().is_ok());
        assert_eq!(
            proof.abi().evaluate_words([0, 0, 0, 2, 3]).unwrap(),
            crate::LineAbiObservation::Value(0)
        );
        // Reservation applies only to the status selector, not to the full
        // width report words or their possible embedded bytes.
        for value in [255, u64::MAX] {
            assert_eq!(
                proof.abi().evaluate_words([value, 0, 0, 2, 0]).unwrap(),
                crate::LineAbiObservation::Value(value)
            );
        }
        // Maximum ordinary nonreserved status remains legitimate.
        assert!(prove_line_report_status(source("254", "")).is_ok());
        // Generic output can return 255, but the additional future
        // report-write status separation must reject this actual source.
        let generic = source("255", "");
        let fields = prove_line_output_fields(&generic).unwrap();
        let abi = prepare_line_output_abi(&fields).unwrap();
        assert_eq!(
            abi.evaluate_words([0, 0, 0, 2, 3]).unwrap(),
            crate::LineAbiObservation::Value(255)
        );
        assert!(matches!(prove_line_report_status(generic),
            Err(LineReportStatusError::Status(f)) if f.iter().any(|f| f.verdict == Verdict::Refuted)));
        // A conditional reserved value on read failure is also excluded.
        // Construct this branch directly so the counterexample can be
        // replayed without any modular helper abstraction.
        let branch = rable_mir::pure_line_output::lower_project(vec![RawModuleUnit {
            path: vec![],
            offset: 0,
            file: rable_syntax::parse_project_module(
                r#"
                struct Output {lo:u64, hi:u64, used:u64, status:u8}
                #[verified] fn main()->Output effects[Io] ensures{true} {
                    let mut a:u64=0; let mut b:u64=0; let mut c:u64=0;
                    let k:u8=io_read_line16(&mut a,&mut b,&mut c);
                    if k==4 {return new Output {lo:a,hi:b,used:c,status:255};}
                    return new Output {lo:a,hi:b,used:c,status:0};
                }
            "#,
            )
            .unwrap(),
        }])
        .unwrap();
        let also_255 = crate::verify_pure_line_output(&branch).unwrap();
        assert!(matches!(prove_line_report_status(also_255),
            Err(LineReportStatusError::Status(f)) if f.iter().any(|f| f.verdict == Verdict::Refuted)));
        // A correct concrete zero return is not enough when the helper's
        // abstract contract does not establish that fact for this proof.
        let weak = source(
            "helper(k)",
            "#[verified] #[total] fn helper(k:u8)->u8 ensures{true}{return 0;}",
        );
        assert!(matches!(prove_line_report_status(weak),
            Err(LineReportStatusError::Status(f)) if f.iter().any(|f| f.verdict == Verdict::Unknown)));

        let other = prove_line_report_status(source("1", "")).unwrap();
        proof.status = other.status;
        assert!(proof.checked_ordinary().is_err());
        proof.abi = other.abi;
        assert!(proof.checked_ordinary().is_err());
    }
}
