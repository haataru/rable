//! Source lowering is staged separately. Do not select this profile from the
//! ordinary compiler before typed source, proof and reference gates agree.
use super::ResourceProgram;
use rable_syntax::{Diagnostic, Program, Span};

pub fn lower_source(_: &Program) -> Result<ResourceProgram, Vec<Diagnostic>> {
    Err(vec![Diagnostic {
        span: Span::default(),
        message: "resource source lowering not admitted yet".into(),
    }])
}
