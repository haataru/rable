//! Strict versioned text encoding of independent linear certificates.
use rable_logic::linear::{BranchCertificate, Certificate, certify_query, check_query_certificate};
use std::fmt::Write as _;
use std::fs;
use std::io::Read;
use std::path::Path;

const QUERY_BYTES: usize = 2 * 1024 * 1024;
const CERT_BYTES: usize = 16 * 1024 * 1024;
const MAX_BRANCHES: usize = 256;
const MAX_ROWS: usize = 1024;
const HEADER: &str = "rable-linear-v1";

fn bounded_utf8(path: &Path, limit: usize) -> Result<String, String> {
    let mut bytes = Vec::new();
    fs::File::open(path)
        .and_then(|f| f.take(limit as u64 + 1).read_to_end(&mut bytes))
        .map_err(|e| format!("{}: {e}", path.display()))?;
    if bytes.len() > limit {
        return Err(format!(
            "{}: linear resource limit: input byte budget",
            path.display()
        ));
    }
    String::from_utf8(bytes).map_err(|_| format!("{}: invalid UTF-8 input", path.display()))
}
fn certificate_text(cert: &Certificate) -> String {
    let mut out = format!("{HEADER}\nbranches {}\n", cert.branches.len());
    for branch in &cert.branches {
        let _ = writeln!(out, "branch {}", branch.multipliers.len());
        for (row, weight) in &branch.multipliers {
            let _ = writeln!(out, "{row} {weight}");
        }
    }
    out
}
fn number<T: std::str::FromStr>(t: Option<&str>, what: &str) -> Result<T, String> {
    let tok = t.ok_or_else(|| format!("missing {what}"))?;
    if tok.is_empty() || !tok.bytes().all(|b| b.is_ascii_digit()) {
        return Err(format!("invalid {what}"));
    }
    tok.parse().map_err(|_| format!("invalid {what}"))
}
fn parse_certificate(text: &str) -> Result<Certificate, String> {
    if text.len() > CERT_BYTES {
        return Err("certificate byte budget exceeded".into());
    }
    let mut words = text.split_ascii_whitespace();
    if words.next() != Some(HEADER) || words.next() != Some("branches") {
        return Err("expected rable-linear-v1 branches".into());
    }
    let n: usize = number(words.next(), "branch count")?;
    if n > MAX_BRANCHES {
        return Err("too many branches".into());
    }
    let mut branches = Vec::with_capacity(n);
    for _ in 0..n {
        if words.next() != Some("branch") {
            return Err("expected branch".into());
        }
        let count: usize = number(words.next(), "row count")?;
        if count == 0 || count > MAX_ROWS {
            return Err("branch must contain 1..1024 multipliers".into());
        }
        let mut multipliers = Vec::with_capacity(count);
        for _ in 0..count {
            let row: usize = number(words.next(), "row index")?;
            let weight: i128 = number(words.next(), "positive multiplier")?;
            if row >= MAX_ROWS
                || weight <= 0
                || multipliers.last().is_some_and(|(prev, _)| *prev >= row)
            {
                return Err("invalid or unordered row index/multiplier".into());
            }
            multipliers.push((row, weight));
        }
        branches.push(BranchCertificate { multipliers });
    }
    if words.next().is_some() {
        return Err("unexpected trailing tokens".into());
    }
    Ok(Certificate { branches })
}
pub fn certify_query_file(path: &Path) -> Result<u8, String> {
    let input = bounded_utf8(path, QUERY_BYTES)?;
    let cert = certify_query(&input).map_err(|e| format!("{}: {e}", path.display()))?;
    print!("{}", certificate_text(&cert));
    Ok(0)
}
pub fn check_query_file(path: &Path, proof: &Path) -> Result<u8, String> {
    let query = bounded_utf8(path, QUERY_BYTES)?;
    let text = bounded_utf8(proof, CERT_BYTES)?;
    let cert = parse_certificate(&text)
        .map_err(|e| format!("{}: invalid linear certificate: {e}", proof.display()))?;
    check_query_certificate(&query, &cert).map_err(|e| format!("{}: {e}", path.display()))?;
    println!(
        "checked linear contradiction certificate: {}",
        path.display()
    );
    Ok(0)
}

pub fn export_program(path: &Path, program: &rable_logic::CertifiedProgram) -> String {
    use crate::report_json::quoted;
    let mut out = String::from("{\"schema_version\":1,\"file\":");
    quoted(&mut out, &path.to_string_lossy());
    let _ = write!(
        out,
        ",\"total_queries\":{},\"certified_unsat_queries\":{},\"certificates\":[",
        program.total_queries(),
        program.certificates().len()
    );
    for (i, c) in program.certificates().iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(out, "{{\"query_id\":{},\"function\":", c.query_id);
        quoted(&mut out, &c.function);
        out.push_str(",\"obligation\":");
        quoted(&mut out, &c.obligation);
        out.push_str(",\"query\":");
        quoted(&mut out, &c.query);
        out.push_str(",\"certificate\":");
        quoted(&mut out, &certificate_text(&c.certificate));
        out.push('}');
    }
    out.push_str("]}\n");
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn text_format_strict_roundtrip() {
        let c = Certificate {
            branches: vec![
                BranchCertificate {
                    multipliers: vec![(0, 1), (3, i128::MAX)],
                },
                BranchCertificate {
                    multipliers: vec![(8, 5)],
                },
            ],
        };
        assert_eq!(parse_certificate(&certificate_text(&c)).unwrap(), c);
        let empty = Certificate { branches: vec![] };
        assert_eq!(parse_certificate(&certificate_text(&empty)).unwrap(), empty);
        for malformed in [
            "",
            "rable-linear-v1 branches 257",
            "rable-linear-v1 branches 0 branch 0",
            "rable-linear-v1 branches 1 branch 0",
            "rable-linear-v1 branches 1 branch 2 0 1 0 1",
            "rable-linear-v1 branches 1 branch 1 1 0",
            "rable-linear-v1 branches 1 branch 1 1 +1",
            "rable-linear-v1 branches 1 branch 1 1 -1",
            "rable-linear-v1 branches 1 branch 1 1024 1",
            "rable-linear-v1 branches 1 branch 1 0 1 trailing",
        ] {
            assert!(parse_certificate(malformed).is_err(), "{malformed}");
        }
    }
}
