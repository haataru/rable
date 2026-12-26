//! File interface shared by the standalone checker and the Rable CLI.
use crate::kernel::{KernelError, Limits, check_closed, parse_theorem};
use crate::surface::{MAX_LIBRARIES, MAX_SOURCE_BYTES, check_module, check_module_with_libraries};
use std::fs::File;
use std::io::Read;
use std::path::{Path, PathBuf};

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

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FailureKind {
    Invalid,
    Inconclusive,
    Io,
}

/// A failed document check, preserving the underlying diagnostic.
#[derive(Debug, Eq, PartialEq)]
pub struct Failure {
    pub kind: FailureKind,
    pub diagnostic: String,
}

impl From<KernelError> for Failure {
    fn from(error: KernelError) -> Self {
        let kind = match error {
            KernelError::Invalid(_) => FailureKind::Invalid,
            KernelError::ResourceLimit(_) => FailureKind::Inconclusive,
        };
        Self {
            kind,
            diagnostic: error.to_string(),
        }
    }
}

pub fn check_file(path: &Path, kind: Kind) -> Result<Summary, String> {
    check_file_detailed(path, kind).map_err(|error| error.diagnostic)
}

/// Read at most one byte past the remaining allowance to distinguish
/// exhaustion from EOF. Invalid UTF-8 is not a term.
fn read_source(path: &Path, remaining: usize) -> Result<String, Failure> {
    let mut bytes = Vec::new();
    File::open(path)
        .and_then(|f| f.take(remaining as u64 + 1).read_to_end(&mut bytes))
        .map_err(|e| Failure {
            kind: FailureKind::Io,
            diagnostic: e.to_string(),
        })?;
    if bytes.len() > remaining {
        return Err(KernelError::ResourceLimit("source byte budget exceeded".into()).into());
    }
    String::from_utf8(bytes).map_err(|_| KernelError::Invalid("source must be UTF-8".into()).into())
}

pub fn check_file_detailed(path: &Path, kind: Kind) -> Result<Summary, Failure> {
    let text = read_source(path, MAX_SOURCE_BYTES)?;
    let limits = Limits::default();
    match kind {
        Kind::Theorem => {
            let theorem = parse_theorem(&text, limits)?;
            check_closed(&theorem.proof, &theorem.ty, limits).map_err(|error| {
                let mut failure = Failure::from(error);
                failure.diagnostic = format!("{}: {}", theorem.name, failure.diagnostic);
                failure
            })?;
            Ok(Summary::Theorem(theorem.name))
        }
        Kind::Module => {
            let module = check_module(&text, limits)?;
            Ok(Summary::Module {
                name: module.name,
                declarations: module.declarations.len(),
            })
        }
    }
}

/// Check a named module with caller-selected local library files. The file
/// layer enforces the aggregate byte limit while reading, before passing
/// any source to the checker. The single-document entry point is unchanged.
pub fn check_module_files_detailed(path: &Path, libraries: &[PathBuf]) -> Result<Summary, Failure> {
    if libraries.is_empty() {
        return check_file_detailed(path, Kind::Module);
    }
    if libraries.len() > MAX_LIBRARIES {
        return Err(KernelError::ResourceLimit("module library limit (16)".into()).into());
    }
    let text = read_source(path, MAX_SOURCE_BYTES)?;
    let mut remaining = MAX_SOURCE_BYTES - text.len();
    let mut sources = Vec::with_capacity(libraries.len());
    for library in libraries {
        let source = read_source(library, remaining).map_err(|mut failure| {
            failure.diagnostic = format!("library {}: {}", library.display(), failure.diagnostic);
            failure
        })?;
        remaining -= source.len();
        sources.push(source);
    }
    let library_texts: Vec<_> = sources.iter().map(String::as_str).collect();
    let limits = Limits {
        steps: 1_000_000,
        ..Limits::default()
    };
    let module = check_module_with_libraries(&text, &library_texts, limits)?;
    Ok(Summary::Module {
        name: module.name,
        declarations: module.declarations.len(),
    })
}
