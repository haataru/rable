//! Versioned, fixed-shape JSON. Diagnostic strings are untrusted source data;
//! all strings pass through the same encoder (including controls and paths).
use crate::project::SourceFile;
use rable_logic::{Report, Verdict};
use rable_syntax::Diagnostic;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

#[derive(Debug)]
pub struct FrontEndFailure {
    stage: &'static str,
    entries: Vec<Entry>,
}
#[derive(Debug)]
struct Entry {
    message: String,
    file: Option<PathBuf>,
    location: Option<Location>,
}
#[derive(Debug)]
struct Location {
    line: usize,
    column: usize,
    start: usize,
    end: usize,
}

impl FrontEndFailure {
    pub fn message(stage: &'static str, message: String) -> Self {
        Self {
            stage,
            entries: vec![Entry {
                message,
                file: None,
                location: None,
            }],
        }
    }
    pub fn message_at(stage: &'static str, path: &Path, message: String) -> Self {
        Self {
            stage,
            entries: vec![Entry {
                message,
                file: Some(path.to_owned()),
                location: None,
            }],
        }
    }
    pub fn diagnostics(
        stage: &'static str,
        sources: &[SourceFile],
        errors: Vec<Diagnostic>,
    ) -> Self {
        if errors.is_empty() {
            return Self::message(stage, "no diagnostic provided".into());
        }
        Self {
            stage,
            entries: errors
                .into_iter()
                .map(|d| {
                    let Some(file) = sources
                        .iter()
                        .find(|f| (f.offset..=f.offset + f.source.len()).contains(&d.span.start))
                    else {
                        return Entry {
                            message: d.message,
                            file: None,
                            location: None,
                        };
                    };
                    let source = &file.source;
                    let start = d.span.start - file.offset;
                    let end = d
                        .span
                        .end
                        .saturating_sub(file.offset)
                        .min(source.len())
                        .max(start);
                    let mut boundary = start;
                    while !source.is_char_boundary(boundary) {
                        boundary -= 1;
                    }
                    let prefix = &source[..boundary];
                    Entry {
                        message: d.message,
                        file: Some(file.path.clone()),
                        location: Some(Location {
                            start,
                            end,
                            line: prefix.bytes().filter(|b| *b == b'\n').count() + 1,
                            column: prefix.rsplit('\n').next().unwrap_or("").chars().count() + 1,
                        }),
                    }
                })
                .collect(),
        }
    }
    pub fn human(&self, path: &Path) -> String {
        let mut out = String::new();
        for e in &self.entries {
            let path = e.file.as_deref().unwrap_or(path);
            match &e.location {
                Some(l) => {
                    let _ = writeln!(
                        out,
                        "{}:{}:{}: {}: {} (bytes {}..{})",
                        path.display(),
                        l.line,
                        l.column,
                        self.stage,
                        e.message,
                        l.start,
                        l.end
                    );
                }
                None => {
                    let _ = writeln!(out, "{}: {}: {}", path.display(), self.stage, e.message);
                }
            }
        }
        out.trim_end().to_owned()
    }
}

pub fn admitted(report: &Report) -> bool {
    report.verified.is_some() && report.findings.iter().all(|f| f.verdict == Verdict::Proved)
}
pub(crate) fn quoted(out: &mut String, s: &str) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            c if c <= '\u{001f}' => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            _ => out.push(c),
        }
    }
    out.push('"');
}
fn status(v: &Verdict) -> &'static str {
    match v {
        Verdict::Proved => "proved",
        Verdict::Refuted => "refuted",
        Verdict::Unknown => "unknown",
    }
}

/// Write diagnostic entries into an already open JSON array.
pub(crate) fn diagnostics(out: &mut String, failure: Option<&FrontEndFailure>) {
    if let Some(f) = failure {
        for (i, d) in f.entries.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str("{\"stage\":");
            quoted(out, f.stage);
            out.push_str(",\"message\":");
            quoted(out, &d.message);
            if let Some(file) = &d.file {
                out.push_str(",\"file\":");
                quoted(out, &file.to_string_lossy());
            }
            out.push_str(",\"location\":");
            match &d.location {
                None => out.push_str("null"),
                Some(l) => {
                    let _ = write!(
                        out,
                        "{{\"start_byte\":{},\"end_byte\":{},\"line\":{},\"column\":{}}}",
                        l.start, l.end, l.line, l.column
                    );
                }
            }
            out.push('}');
        }
    }
}

pub fn document(path: &Path, result: &Result<Report, FrontEndFailure>) -> String {
    let mut out = String::from("{\"schema_version\":1,\"file\":");
    quoted(&mut out, &path.to_string_lossy());
    let is_admitted = result.as_ref().is_ok_and(admitted);
    let overall = match result {
        Err(_) => "error",
        Ok(_) if is_admitted => "verified",
        Ok(r) if r.findings.iter().any(|f| f.verdict == Verdict::Refuted) => "refuted",
        Ok(_) => "unknown",
    };
    out.push_str(",\"status\":");
    quoted(&mut out, overall);
    let _ = write!(out, ",\"admitted\":{is_admitted},\"diagnostics\":[");
    diagnostics(&mut out, result.as_ref().err());
    out.push_str("],\"findings\":[");
    if let Ok(r) = result {
        for (i, f) in r.findings.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            let _ = write!(out, "{{\"id\":{},\"function\":", i + 1);
            quoted(&mut out, &f.function);
            out.push_str(",\"obligation\":");
            quoted(&mut out, &f.obligation);
            out.push_str(",\"status\":");
            quoted(&mut out, status(&f.verdict));
            out.push_str(",\"counterexample\":[");
            for (j, (name, value)) in f.counterexample.iter().enumerate() {
                if j > 0 {
                    out.push(',');
                }
                out.push_str("{\"name\":");
                quoted(&mut out, name);
                out.push_str(",\"value\":");
                quoted(&mut out, value);
                out.push('}');
            }
            out.push_str("]}");
        }
    }
    out.push_str("]}");
    out
}

/// Records raw SMT feasibility queries as well as negated proof goals.
/// Query results are not verifier verdicts and cannot create an admission witness.
pub fn trace_document(
    path: &Path,
    result: &Result<Report, FrontEndFailure>,
    queries: &[rable_logic::QueryRecord],
) -> String {
    use rable_logic::QueryOutcome;
    let mut out = String::from("{\"schema_version\":1,\"verification\":");
    out.push_str(&document(path, result));
    let complete = match result {
        Err(_) => true,
        Ok(r) => !r
            .findings
            .iter()
            .any(|f| f.obligation.contains("exported queries are partial")),
    };
    let _ = write!(out, ",\"trace_complete\":{complete},\"queries\":[");

    for (i, q) in queries.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(out, "{{\"id\":{},\"function\":", q.id);
        quoted(&mut out, &q.function);
        out.push_str(",\"obligation\":");
        quoted(&mut out, &q.obligation);
        out.push_str(",\"solver_outcome\":");
        quoted(
            &mut out,
            match q.outcome {
                QueryOutcome::Unsat => "unsat",
                QueryOutcome::Sat => "sat",
                QueryOutcome::Unknown => "unknown",
            },
        );
        out.push_str(",\"detail\":");
        if let Some(d) = &q.detail {
            quoted(&mut out, d);
        } else {
            out.push_str("null");
        }
        out.push_str(",\"smtlib\":");
        quoted(&mut out, &q.smtlib);
        out.push('}');
    }
    out.push_str("]}\n");
    out
}

#[cfg(test)]
mod tests {
    #[test]
    fn json_strings_escape_quotes_backslash_controls() {
        let mut out = String::new();
        super::quoted(&mut out, "a\"\\\n\r\0\u{001f}雪");
        assert_eq!(out, r#""a\"\\\u000a\u000d\u0000\u001f雪""#);
    }
}
