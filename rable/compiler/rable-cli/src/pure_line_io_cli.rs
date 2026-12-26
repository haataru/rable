//! Report the conditional proof of the closed single-line continuation.
use crate::{project, report_json};
use rable_logic::{Finding, Verdict, verify_pure_line_io};
use rable_mir::pure_line_io::MAX_READS;
use std::fmt::Write as _;
use std::path::Path;

const DESCRIPTION: &str = "This command checks the pure continuation for every completed modeled LF-framed read status and length, over arbitrary packed words. Host read progress, exact byte transport and native correspondence are not established by this command. No executable admission.";

pub(super) fn verify(path: &Path, json: bool) -> Result<u8, String> {
    let plan = project::load_pure_line_io(path);
    let proof = plan.as_ref().ok().map(verify_pure_line_io);
    let proved = matches!(proof, Some(Ok(_)));
    let findings: &[Finding] = match &proof {
        Some(Ok(proof)) => proof.findings(),
        Some(Err(findings)) => findings,
        None => &[],
    };
    let status = if proved {
        "verified"
    } else if plan.is_err() {
        "error"
    } else if findings.iter().any(|f| f.verdict == Verdict::Refuted) {
        "refuted"
    } else {
        "unknown"
    };
    if json {
        let mut out = String::from(
            "{\"schema_version\":1,\"profile\":\"bounded-line-stdio-continuation-proof-only\",\"file\":",
        );
        report_json::quoted(&mut out, &path.to_string_lossy());
        out.push_str(",\"status\":");
        report_json::quoted(&mut out, status);
        let _ = write!(
            out,
            ",\"admitted\":false,\"proof_verified\":{proved},\"execution_supported\":false,\"transport_verified\":false,\"modeled_read_bound\":{MAX_READS},\"description\":"
        );
        report_json::quoted(&mut out, DESCRIPTION);
        out.push_str(",\"diagnostics\":[");
        report_json::diagnostics(&mut out, plan.as_ref().err());
        out.push_str("],\"findings\":[");
        for (i, f) in findings.iter().enumerate() {
            if i != 0 {
                out.push(',');
            }
            let _ = write!(out, "{{\"id\":{},\"function\":", i + 1);
            report_json::quoted(&mut out, &f.function);
            out.push_str(",\"obligation\":");
            report_json::quoted(&mut out, &f.obligation);
            out.push_str(",\"status\":");
            report_json::quoted(
                &mut out,
                match f.verdict {
                    Verdict::Proved => "proved",
                    Verdict::Refuted => "refuted",
                    Verdict::Unknown => "unknown",
                },
            );
            out.push_str(",\"counterexample\":[");
            for (j, (name, value)) in f.counterexample.iter().enumerate() {
                if j != 0 {
                    out.push(',');
                }
                out.push_str("{\"name\":");
                report_json::quoted(&mut out, name);
                out.push_str(",\"value\":");
                report_json::quoted(&mut out, value);
                out.push('}');
            }
            out.push_str("]}");
        }
        out.push_str("]}");
        println!("{out}");
    } else if let Err(failure) = plan {
        return Err(failure.human(path));
    } else if proved {
        println!("{}: verified: {DESCRIPTION}", path.display());
    } else {
        for f in findings.iter().filter(|f| f.verdict != Verdict::Proved) {
            eprintln!("{}: {:?}: {}", f.function, f.verdict, f.obligation);
        }
        return Err(format!(
            "{}: {status}: line stdio continuation not proved",
            path.display()
        ));
    }
    Ok(if proved { 0 } else { 1 })
}
