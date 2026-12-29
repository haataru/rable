//! Backend-neutral retained resource graph evidence, shared by the original
//! legacy producer and the explicit own report-only route. No producer,
//! publication, or execution authority is derived from these helpers.
use rable_logic::PreparedBoundedResourceGraph;
use rable_semantics::{
    ResourceFixtureAllocation, ResourceGraphFrame, ResourceGraphObservation,
    model_closed_resource_graph_elf,
};
use std::{fs, path::Path};

pub(crate) const FUEL: u64 = 5_000_000;

pub(crate) struct PreparedGraphFixture<'g, 'p, 'proof> {
    pub(crate) graph: &'g PreparedBoundedResourceGraph<'p, 'proof>,
    pub(crate) bytes: Vec<u8>,
    pub(crate) entry: u16,
    pub(crate) frames: Vec<ResourceGraphFrame>,
}

pub(crate) struct RetainedGraphImage {
    pub(crate) directory: tempfile::TempDir,
    pub(crate) path: std::path::PathBuf,
    device: u64,
    inode: u64,
    pub(crate) file: fs::File,
}

impl RetainedGraphImage {
    pub(crate) fn check(&self, bytes: &[u8]) -> Result<(), String> {
        self.check_mode(bytes, 0o400)
    }

    pub(crate) fn check_mode(&self, bytes: &[u8], mode: u32) -> Result<(), String> {
        use std::os::unix::fs::{FileExt, MetadataExt};
        let identity = |meta: &fs::Metadata| {
            meta.is_file()
                && meta.dev() == self.device
                && meta.ino() == self.inode
                && meta.nlink() == 1
                && meta.mode() & 0o7777 == mode
                && meta.len() == bytes.len() as u64
        };
        let path_meta = || fs::symlink_metadata(&self.path).map_err(|e| e.to_string());
        let held_meta = || self.file.metadata().map_err(|e| e.to_string());
        if !identity(&path_meta()?)
            || !identity(&held_meta()?)
            || fs::canonicalize(&self.path).map_err(|e| e.to_string())? != self.path
            || self.path.parent()
                != Some(
                    fs::canonicalize(self.directory.path())
                        .map_err(|e| e.to_string())?
                        .as_path(),
                )
        {
            return Err("retained resource graph changed or escaped its private directory".into());
        }
        let mut actual = vec![0; bytes.len()];
        self.file
            .read_exact_at(&mut actual, 0)
            .map_err(|e| e.to_string())?;
        if actual != bytes || !identity(&path_meta()?) || !identity(&held_meta()?) {
            return Err("retained resource graph changed or escaped its private directory".into());
        }
        Ok(())
    }

    #[cfg(feature = "own-o0-resource-model")]
    pub(crate) fn check_private_directory(&self, directory_file: &fs::File) -> Result<(), String> {
        use std::os::unix::fs::MetadataExt;
        let held = directory_file.metadata().map_err(|why| why.to_string())?;
        let named = fs::symlink_metadata(self.directory.path()).map_err(|why| why.to_string())?;
        if !held.is_dir()
            || !named.is_dir()
            || held.dev() != named.dev()
            || held.ino() != named.ino()
            || held.mode() & 0o7777 != 0o700
            || named.mode() != held.mode()
        {
            return Err("retained resource model private directory differs".into());
        }
        Ok(())
    }

    #[cfg(feature = "own-o0-resource-model")]
    pub(crate) fn readback_and_close(
        self,
        bytes: &[u8],
        directory_file: fs::File,
    ) -> Result<Vec<u8>, String> {
        use std::os::unix::fs::FileExt;
        self.check_private_directory(&directory_file)?;
        self.check(bytes)?;
        let mut readback = vec![0; bytes.len()];
        self.file
            .read_exact_at(&mut readback, 0)
            .map_err(|why| why.to_string())?;
        if readback != bytes {
            return Err("retained resource model final byte readback differs".into());
        }
        self.check(bytes)?;
        self.check_private_directory(&directory_file)?;
        let Self {
            directory, file, ..
        } = self;
        drop(file);
        drop(directory_file);
        directory.close().map_err(|why| why.to_string())?;
        Ok(readback)
    }

    #[cfg(any(test, feature = "legacy-cranelift"))]
    pub(crate) fn change_mode(&self, bytes: &[u8], from: u32, to: u32) -> Result<(), String> {
        use std::os::unix::fs::PermissionsExt;
        self.check_mode(bytes, from)?;
        self.file
            .set_permissions(fs::Permissions::from_mode(to))
            .map_err(|e| e.to_string())?;
        self.check_mode(bytes, to)
    }

    // Test-only fixed-source physical gate access. These borrow the same
    // original held image and its compiler-owned private directory; they do
    // not create a public or caller-selected process/filename route.
    #[cfg(test)]
    pub(crate) fn fixed_test_paths(&self) -> (&Path, &Path) {
        (&self.path, self.directory.path())
    }
}

/// Retain the same original compiler-produced image at mode 0400. Both
/// graph consumers create their own private directory and output name; this
/// helper has no publication, execution or caller-selected input authority.
pub(crate) fn retain_graph_image(
    directory: tempfile::TempDir,
    output: &Path,
) -> Result<(RetainedGraphImage, Vec<u8>), String> {
    use std::os::unix::fs::{MetadataExt, PermissionsExt};
    let file = fs::File::open(output).map_err(|e| e.to_string())?;
    file.set_permissions(fs::Permissions::from_mode(0o400))
        .map_err(|e| e.to_string())?;
    let bytes = read_fixture_image(output)?;
    let path = fs::canonicalize(output).map_err(|e| e.to_string())?;
    let meta = file.metadata().map_err(|e| e.to_string())?;
    let image = RetainedGraphImage {
        directory,
        path,
        device: meta.dev(),
        inode: meta.ino(),
        file,
    };
    image.check(&bytes)?;
    Ok((image, bytes))
}

impl PreparedGraphFixture<'_, '_, '_> {
    pub(crate) fn observe(
        &self,
        schedule: &[ResourceFixtureAllocation],
    ) -> Result<ResourceGraphObservation, String> {
        if self.frames.len() != self.graph.reachable_functions().len()
            || self
                .frames
                .iter()
                .zip(self.graph.reachable_functions())
                .any(|(frame, &id)| usize::from(frame.function) != id)
            || usize::from(self.entry) != self.graph.entry()
        {
            return Err("resource graph capture differs from immutable closure".into());
        }
        // The raw observer has a global three-response budget. This sealed
        // fixture additionally binds the response extent to its exact
        // graph, while still allowing unused suffixes within that bound.
        if schedule.len() > self.graph.entry_bound().positive_reserve_sites {
            return Err("resource graph allocation schedule budget exceeded".into());
        }
        model_closed_resource_graph_elf(&self.bytes, FUEL, self.entry, &self.frames, schedule)
    }
}

pub(crate) fn read_fixture_image(path: &Path) -> Result<Vec<u8>, String> {
    // Bound every read independently of compiler output. Reject symlinks
    // and nonregular files, and check the actual complete byte count.
    use std::io::Read;
    const MAX_IMAGE: u64 = 16 * 1024 * 1024;
    if !fs::symlink_metadata(path)
        .map_err(|e| e.to_string())?
        .is_file()
    {
        return Err("private resource fixture is not a regular file".into());
    }
    let file = fs::File::open(path).map_err(|e| e.to_string())?;
    let meta = file.metadata().map_err(|e| e.to_string())?;
    if !meta.is_file() || meta.len() > MAX_IMAGE {
        return Err("private resource fixture image outside budget".into());
    }
    let mut bytes = Vec::new();
    file.take(MAX_IMAGE + 1)
        .read_to_end(&mut bytes)
        .map_err(|e| e.to_string())?;
    if bytes.len() as u64 != meta.len() || bytes.len() as u64 > MAX_IMAGE {
        return Err("private resource fixture image outside budget or changed length".into());
    }
    Ok(bytes)
}

// Use the original checker and report sources in the mutually exclusive
// no-legacy normal build. Legacy/test keeps its original module hierarchy,
// including the exact test IDs, and both producer paths share this fixture.
#[cfg(all(
    feature = "own-o0-resource-model",
    not(any(test, feature = "legacy-cranelift"))
))]
#[path = "closed_resource_graph_check.rs"]
mod check;
#[cfg(all(
    feature = "own-o0-resource-model",
    not(any(test, feature = "legacy-cranelift"))
))]
#[path = "closed_resource_graph_own_report.rs"]
mod own_report;
#[cfg(all(
    feature = "own-o0-resource-model",
    not(any(test, feature = "legacy-cranelift"))
))]
pub use own_report::{
    OwnO0ByteResourceHistory, OwnO0ByteResourceLinkedArtifact, OwnO0ByteResourceModelReport,
    OwnO0ByteResourceOutcome, compile_experimental_own_byte_resource_linked,
    validate_experimental_own_byte_resource_model,
};
