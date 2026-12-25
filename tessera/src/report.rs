use std::{fmt::Write as _, path::Path};
use tessera::document::{Failure, FailureKind, Kind, Summary};

fn quote(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\u{0}'..='\u{1f}' => write!(out, "\\u{:04x}", c as u32).unwrap(),
            _ => out.push(c),
        }
    }
    out.push('"');
    out
}

pub fn json(path: &Path, kind: Kind, checked: &Result<Summary, Failure>) -> String {
    let kind = match kind {
        Kind::Theorem => "theorem",
        Kind::Module => "module",
    };
    let path = quote(&path.to_string_lossy());
    let (status, name, declarations, diagnostic) = match checked {
        Ok(Summary::Theorem(name)) => ("proved", quote(name), "1".into(), "null".into()),
        Ok(Summary::Module { name, declarations }) => (
            "proved",
            quote(name),
            declarations.to_string(),
            "null".into(),
        ),
        Err(failure) => {
            let status = match failure.kind {
                FailureKind::Invalid => "invalid",
                FailureKind::Inconclusive => "inconclusive",
                FailureKind::Io => "io_error",
            };
            (
                status,
                "null".into(),
                "null".into(),
                quote(&failure.diagnostic),
            )
        }
    };
    format!(
        "{{\"kind\":\"{kind}\",\"path\":{path},\"status\":\"{status}\",\"name\":{name},\"declarations\":{declarations},\"diagnostic\":{diagnostic}}}"
    )
}

#[cfg(test)]
mod tests {
    use super::quote;

    #[test]
    fn quote_handles_json_metacharacters_without_losing_unicode() {
        assert_eq!(
            quote("a\"b\\c\n\r\t\0\u{1f}\u{96ea}"),
            concat!(r#""a\"b\\c\u000a\u000d\u0009\u0000\u001f"#, "\u{96ea}\"")
        );
    }
}
