use crate::project;
use rable_logic::{
    LineOutputError, LineOutputFieldError, LineOutputProof, Verdict, prove_line_output_fields,
    verify_pure_line_output,
};
use rable_semantics::bounded_line_reference::ReadOutcome;
use std::fmt::Write as _;
use std::path::Path;

fn checked(path: &Path) -> Result<LineOutputProof, String> {
    let plan = project::load_pure_line_output(path).map_err(|failure| failure.human(path))?;
    verify_pure_line_output(&plan).map_err(|why| match why {
        LineOutputError::Shape(reason) => reason,
        LineOutputError::Ordinary(findings) => {
            let reason = findings
                .iter()
                .find(|f| f.verdict != Verdict::Proved)
                .map_or_else(
                    || "no complete ordinary proof".into(),
                    |f| format!("{}: {:?}: {}", f.function, f.verdict, f.obligation),
                );
            format!(
                "{}: line output continuation not proved: {reason}",
                path.display()
            )
        }
    })
}

pub(super) fn verify(path: &Path) -> Result<u8, String> {
    checked(path)?;
    println!(
        "{}: proved pure line output continuation and typed extent. No actual stdout or executable admission.",
        path.display()
    );
    Ok(0)
}

pub(super) fn interpret(
    path: &Path,
    cases: &[Vec<ReadOutcome>],
    fields: bool,
) -> Result<u8, String> {
    let proof = checked(path)?;
    let field_proof = fields
        .then(|| prove_line_output_fields(&proof))
        .transpose()
        .map_err(|why| match why {
            LineOutputFieldError::Shape(reason) => reason,
            LineOutputFieldError::Ordinary(findings) => {
                let reason = findings
                    .iter()
                    .find(|f| f.verdict != Verdict::Proved)
                    .map_or_else(
                        || "no complete ordinary proof".into(),
                        |f| format!("{}: {:?}: {}", f.function, f.verdict, f.obligation),
                    );
                format!("line output field projection not proved: {reason}")
            }
        })?;
    let profile = if fields {
        "bounded-line-output-fields-reference-only"
    } else {
        "bounded-line-output-reference-only"
    };
    let mut out = String::from(
        "{\"schema_version\":1,\"profile\":\"bounded-line-output-reference-only\",\"proof_verified\":true,\"admitted\":false,\"execution_supported\":false,\"transport_verified\":false,\"observations\":[",
    );
    out = out.replace("bounded-line-output-reference-only", profile);
    for (index, replies) in cases.iter().enumerate() {
        let evaluated = match &field_proof {
            Some(fields) => fields.interpret(replies).map_err(|why| format!("{why:?}")),
            None => proof.interpret(replies).map_err(|why| format!("{why:?}")),
        }
        .map_err(|why| {
            format!(
                "case {}: line output interpretation inconclusive: {why}",
                index + 1
            )
        })?;
        let input = evaluated.input();
        let result = evaluated.output();
        if index != 0 {
            out.push(',');
        }
        let _ = write!(
            out,
            "{{\"kind\":{},\"lo\":{},\"hi\":{},\"used\":{},\"attempts\":{},\"consumed\":{},\"unused_replies\":{},\"output_lo\":{},\"output_hi\":{},\"output_used\":{},\"status\":{},\"output_hex\":\"",
            input.kind.code(),
            input.lo,
            input.hi,
            input.used,
            input.attempts,
            input.consumed,
            input.unused.len(),
            result.lo(),
            result.hi(),
            result.used(),
            result.status()
        );
        for byte in &result.bytes()[..usize::from(result.used())] {
            let _ = write!(out, "{byte:02x}");
        }
        out.push_str("\"}");
    }
    // An incomplete or failed case produces no partial success report.
    out.push_str("]}");
    println!("{out}");
    Ok(0)
}
