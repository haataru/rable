//! Original typed profile destination preflight, shared by both producers.
use std::{
    fs,
    path::{Path, PathBuf},
};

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
