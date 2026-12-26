//! Verify the exact source continuation for the entire symbolic completed
//! read domain. No enumeration of line contents and no native proof token.
use crate::{Finding, Verdict, verify};
use rable_mir::pure_line_io::PureLineIo;

#[derive(Debug)]
pub struct LineIoProof {
    plan: PureLineIo,
    findings: Vec<Finding>,
}

impl LineIoProof {
    pub fn plan(&self) -> &PureLineIo {
        &self.plan
    }

    pub fn findings(&self) -> &[Finding] {
        &self.findings
    }
}

pub fn verify_pure_line_io(plan: &PureLineIo) -> Result<LineIoProof, Vec<Finding>> {
    let report = verify(plan.projection());
    if report.verified.is_none()
        || !report.findings.iter().all(|f| f.verdict == Verdict::Proved)
        || !report.findings.iter().any(|f| f.function == "main")
    {
        return Err(report.findings);
    }
    // Discard the ordinary proof token. There is intentionally no conversion
    // of this symbolic continuation into an admitted I/O executable.
    Ok(LineIoProof {
        plan: plan.clone(),
        findings: report.findings,
    })
}
