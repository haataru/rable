//! Structural source-owned graph for the first runtime path-pair report.
//! Paths are invocation inputs, not captured source constants. This is a
//! model-only compiler-owned transport envelope, not an argv or File ABI.
use super::{PureFileFoldReport, lower_report_standalone};

pub const PATH_REPORT_MAX_INPUT: usize = 64;
pub const PATH_REPORT_MAX_PATH: usize = 32;
pub const PATH_REPORT_MAX_OUTPUT: usize = 16;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PathFileReport {
    report: PureFileFoldReport,
    input_limit: usize,
}

impl PathFileReport {
    pub fn report(&self) -> &PureFileFoldReport {
        &self.report
    }

    pub fn input_limit(&self) -> usize {
        self.input_limit
    }

    pub fn checked(&self) -> Result<(), String> {
        if self.input_limit > PATH_REPORT_MAX_INPUT {
            return Err("path report input extent exceeds 64 bytes".into());
        }
        self.report.checked_entry()?;
        self.report.fold().checked_entries()?;
        Ok(())
    }
}

/// The pure source has the existing exact fold_init/step/finish/report
/// contract. The two runtime path arguments and linear reader/writer
/// protocol belong to the separate model, not to ordinary pure MIR.
pub fn lower_path_report_standalone(
    source: &rable_syntax::Program,
    input_limit: usize,
) -> Result<PathFileReport, Vec<rable_syntax::Diagnostic>> {
    if input_limit > PATH_REPORT_MAX_INPUT {
        return Err(super::err(
            rable_syntax::Span::default(),
            "path report input extent exceeds 64 bytes",
        ));
    }
    let report = lower_report_standalone(source)?;
    let result = PathFileReport {
        report,
        input_limit,
    };
    result
        .checked()
        .map_err(|why| super::err(rable_syntax::Span::default(), why))?;
    Ok(result)
}
