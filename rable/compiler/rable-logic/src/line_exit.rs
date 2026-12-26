//! Additional pure proof obligation for the bounded-line process-exit rung.
//! A u64 value is never narrowed on the basis of an observed small result.
use crate::{
    Finding, LineAbiError, LineAbiProof, LineIoProof, Verdict, VerifiedProgram, prepare_line_abi,
    verify,
};
use rable_mir::{BinOp, Expr, ExprKind, Program, Ty};

#[derive(Debug)]
pub enum LineExitError {
    Abi(LineAbiError),
    Shape(String),
    SourceBound(Vec<Finding>),
    AbiBound(Vec<Finding>),
}

/// Private ordinary proof tokens for the exact source and ABI graph, with
/// one extra result-range postcondition on each fixed entry. This proves
/// only the pure exit range, not a native I/O admission.
#[derive(Debug)]
pub struct LineExitProof {
    source: LineIoProof,
    abi: LineAbiProof,
    source_bound: VerifiedProgram,
    abi_bound: VerifiedProgram,
}

fn bounded_graph(original: &Program) -> Result<Program, String> {
    let mut graph = original.clone();
    let mut matches = graph.functions.iter_mut().filter(|f| f.name == "main");
    let entry = matches.next().ok_or("missing line exit proof entry")?;
    if matches.next().is_some() || entry.ret != Ty::U64 || !entry.verified || !entry.total {
        return Err("invalid or ambiguous line exit proof entry".into());
    }
    entry.ensures.push(Expr {
        ty: Ty::Bool,
        kind: ExprKind::Binary(
            BinOp::Le,
            Box::new(Expr {
                ty: Ty::U64,
                kind: ExprKind::Result,
            }),
            Box::new(Expr {
                ty: Ty::U64,
                kind: ExprKind::Int(255),
            }),
        ),
    });
    Ok(graph)
}

fn prove_range(graph: &Program) -> Result<VerifiedProgram, Vec<Finding>> {
    let report = verify(graph);
    if !report
        .findings
        .iter()
        .all(|finding| finding.verdict == Verdict::Proved)
        || !report
            .findings
            .iter()
            .any(|finding| finding.function == "main")
    {
        return Err(report.findings);
    }
    report.verified.ok_or(report.findings)
}

impl LineExitProof {
    pub fn source(&self) -> &LineIoProof {
        &self.source
    }

    pub fn abi(&self) -> &LineAbiProof {
        &self.abi
    }

    /// Check exact ordinary proof binding before constructing an object.
    /// The original code and all prior contracts must match; only the
    /// additional independent exit postcondition differs.
    pub fn checked_ordinary(&self) -> Result<&VerifiedProgram, String> {
        let abi = self.abi.checked_ordinary()?;
        if self.abi.plan().source() != self.source.plan()
            || self.source_bound.program() != &bounded_graph(self.source.plan().projection())?
            || self.abi_bound.program() != &bounded_graph(abi.program())?
        {
            return Err(
                "line exit range proof does not match the exact source and ABI graphs".into(),
            );
        }
        Ok(abi)
    }
}

pub fn prove_line_exit(source: LineIoProof) -> Result<LineExitProof, LineExitError> {
    let source_graph = bounded_graph(source.plan().projection()).map_err(LineExitError::Shape)?;
    let source_bound = prove_range(&source_graph).map_err(LineExitError::SourceBound)?;
    let abi = prepare_line_abi(&source).map_err(LineExitError::Abi)?;
    let abi_graph = bounded_graph(abi.plan().graph()).map_err(LineExitError::Shape)?;
    let abi_bound = prove_range(&abi_graph).map_err(LineExitError::AbiBound)?;
    let result = LineExitProof {
        source,
        abi,
        source_bound,
        abi_bound,
    };
    result.checked_ordinary().map_err(LineExitError::Shape)?;
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_mir::RawModuleUnit;

    fn source(value: &str, post: &str) -> LineIoProof {
        let text = format!(
            r#"
            #[verified] fn main()->u64 effects [Io] ensures{{{post}}} {{
                let mut a:u64=0;
                let mut b:u64=0;
                let mut c:u64=0;
                let k:u8=io_read_line16(&mut a,&mut b,&mut c);
                return {value};
            }}
        "#
        );
        let plan = rable_mir::pure_line_io::lower_project(vec![RawModuleUnit {
            path: vec![],
            offset: 0,
            file: rable_syntax::parse_project_module(&text).unwrap(),
        }])
        .unwrap();
        crate::verify_pure_line_io(&plan).unwrap()
    }

    #[test]
    fn exact_range_is_proved_not_sampled_or_truncated() {
        let proof = prove_line_exit(source("255", "result <= 255")).unwrap();
        assert!(proof.checked_ordinary().is_ok());
        let err = prove_line_exit(source("256", "true")).unwrap_err();
        assert!(
            matches!(err, LineExitError::SourceBound(f) if f.iter().any(|f| f.verdict == Verdict::Refuted))
        );
        let err = prove_line_exit(source("a", "true")).unwrap_err();
        assert!(
            matches!(err, LineExitError::SourceBound(f) if f.iter().any(|f| f.verdict == Verdict::Refuted))
        );

        let mut wrong = proof;
        wrong.source_bound =
            prove_range(&bounded_graph(source("1", "result<=255").plan().projection()).unwrap())
                .unwrap();
        assert!(wrong.checked_ordinary().is_err());
    }
}
