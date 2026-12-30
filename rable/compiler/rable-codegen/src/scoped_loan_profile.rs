//! Neutral original scoped-loan finite report and shared typed destination
//! policy. No proof producer, model authority, or publisher lives here.
use std::{
    fs,
    path::{Path, PathBuf},
};

/// Complete and shorter modeled schedules, not Linux process observations.
/// The generated ELF has not been executed by this build operation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ScopedLoanArtifactReport {
    pub modeled_histories: usize,
    pub shorter_histories: usize,
    pub max_growth_responses: usize,
    pub modeled_normal_status: u8,
}

pub(super) fn destination(output: &Path) -> Result<PathBuf, String> {
    let name = output
        .file_name()
        .ok_or("typed-sequence output requires a file name")?;
    let parent = output
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let parent = fs::canonicalize(parent).map_err(|e| format!("output directory: {e}"))?;
    let output = parent.join(name);
    match fs::symlink_metadata(&output) {
        Ok(_) => Err(format!("output already exists: {}", output.display())),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(output),
        Err(e) => Err(format!("cannot check output {}: {e}", output.display())),
    }
}
