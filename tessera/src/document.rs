//! File interface shared by the standalone checker and the Rable CLI.
use crate::kernel::{Limits, check_closed, parse_theorem};
use crate::surface::check_module;
use std::fs::File;
use std::io::Read;
use std::path::Path;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Kind {
    Theorem,
    Module,
}

/// A report, not a proof certificate. No compiler accepts it as admission.
#[derive(Debug, Eq, PartialEq)]
pub enum Summary {
    Theorem(String),
    Module { name: String, declarations: usize },
}

impl Summary {
    pub fn describe(&self, path: &Path) -> String {
        match self {
            Self::Theorem(name) => format!("proved {}: {name}", path.display()),
            Self::Module { name, declarations } => {
                format!(
                    "proved module {}: {name} ({declarations} declarations)",
                    path.display()
                )
            }
        }
    }
}

/// Read at most one byte past the common parser limit to distinguish
/// exhaustion from EOF. Invalid UTF-8 is not a term.
pub fn check_file(path: &Path, kind: Kind) -> Result<Summary, String> {
    const MAX_SOURCE_BYTES: u64 = 8 * 1024 * 1024;
    let mut bytes = Vec::new();
    File::open(path)
        .and_then(|f| f.take(MAX_SOURCE_BYTES + 1).read_to_end(&mut bytes))
        .map_err(|e| e.to_string())?;
    if bytes.len() as u64 > MAX_SOURCE_BYTES {
        return Err("proof checking inconclusive: source byte budget exceeded".into());
    }
    let text = std::str::from_utf8(&bytes)
        .map_err(|_| "invalid proof term: source must be UTF-8".to_string())?;
    let limits = Limits::default();
    match kind {
        Kind::Theorem => {
            let theorem = parse_theorem(text, limits).map_err(|e| e.to_string())?;
            check_closed(&theorem.proof, &theorem.ty, limits)
                .map_err(|e| format!("{}: {e}", theorem.name))?;
            Ok(Summary::Theorem(theorem.name))
        }
        Kind::Module => {
            let module = check_module(text, limits).map_err(|e| e.to_string())?;
            Ok(Summary::Module {
                name: module.name,
                declarations: module.declarations.len(),
            })
        }
    }
}
