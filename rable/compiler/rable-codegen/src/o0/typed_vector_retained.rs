//! Neutral private retained linker output, shared with the fixed Vector
//! regression and normal proof-bound report. Never exposes a path or runs it.
use rable_semantics::{
    ComposedTypedFixturePlan, ComposedTypedObservation, ResourceFixtureAllocation as A,
    model_closed_composed_typed_elf,
};
use std::{
    fs::{self, File},
    io::Read,
    os::unix::fs::{MetadataExt, PermissionsExt},
    path::PathBuf,
};

pub(super) const FUEL: u64 = 5_000_000;
pub(super) const IMAGE_LIMIT: u64 = 16 * 1024 * 1024;
type R<T> = Result<T, String>;
fn err(s: &str) -> String {
    format!("own O0 typed Vec actual model: {s}")
}

/// Owns the originally linked regular file, retains a directory and an open
/// inode, and permits only read-only comparison. There is no path getter or
/// model-to-execution conversion. For every history, read the held inode and
/// check the directory entry independently both before and after the model.
pub(super) struct Retained {
    directory: tempfile::TempDir,
    directory_file: File,
    path: PathBuf,
    file: File,
    pub(super) bytes: Vec<u8>,
}
/// Closed immutable model bytes, never a path or execution handle.
#[cfg(any(
    feature = "own-o0-typed-mutation-model",
    feature = "own-o0-composed-ordinary-held-preflight",
    feature = "own-o0-typed-text-model"
))]
pub(super) struct ClosedTypedReadback {
    pub(super) bytes: Box<[u8]>,
    pub(super) readback: Box<[u8]>,
}

impl Retained {
    pub(super) fn link(object: &[u8], runtime: &[u8]) -> R<Self> {
        let directory = tempfile::tempdir().map_err(|e| e.to_string())?;
        fs::set_permissions(directory.path(), fs::Permissions::from_mode(0o700))
            .map_err(|e| e.to_string())?;
        let directory_file = File::open(directory.path()).map_err(|e| e.to_string())?;
        let path = directory.path().join("private-own-o0-typed-vector-model");
        if path.exists() {
            return Err(err("unexpected preexisting output"));
        }
        crate::link_parts(object, Some(runtime), None, &path)?;
        fs::set_permissions(&path, fs::Permissions::from_mode(0o400)).map_err(|e| e.to_string())?;
        let file = File::open(&path).map_err(|e| e.to_string())?;
        let metadata = file.metadata().map_err(|e| e.to_string())?;
        if metadata.len() == 0 || metadata.len() > IMAGE_LIMIT {
            return Err(err("original retained image length outside bound"));
        }
        let mut bytes = Vec::new();
        (&file)
            .take(IMAGE_LIMIT + 1)
            .read_to_end(&mut bytes)
            .map_err(|e| e.to_string())?;
        let this = Self {
            directory,
            directory_file,
            path,
            file,
            bytes,
        };
        this.check()?;
        Ok(this)
    }
    #[cfg(any(
        feature = "own-o0-single-mutation-held-preflight",
        feature = "own-o0-single-ordinary-held-preflight",
        feature = "own-o0-composed-ordinary-held-preflight"
    ))]
    pub(super) fn initial_mutation_descriptor_dir(&self) -> R<tempfile::TempDir> {
        self.check()?;
        let dir = tempfile::Builder::new()
            .permissions(fs::Permissions::from_mode(0o700))
            .tempdir_in(self.directory.path())
            .map_err(|why| why.to_string())?;
        self.check()?;
        Ok(dir)
    }
    /// Do not accept a structurally identical descriptor fixture belonging to
    /// another candidate. The named parent must be this held private directory.
    #[cfg(feature = "own-o0-composed-ordinary-held-preflight")]
    pub(super) fn check_descriptor_parent(&self, child: &tempfile::TempDir) -> R<()> {
        let parent = child
            .path()
            .parent()
            .ok_or_else(|| err("descriptor parent absent"))?;
        let named = fs::symlink_metadata(parent).map_err(|why| why.to_string())?;
        let held = self
            .directory_file
            .metadata()
            .map_err(|why| why.to_string())?;
        if !named.is_dir()
            || !held.is_dir()
            || named.dev() != held.dev()
            || named.ino() != held.ino()
            || named.mode() & 0o7777 != 0o700
        {
            return Err(err(
                "descriptor fixture is not under original held directory",
            ));
        }
        Ok(())
    }
    pub(super) fn check(&self) -> R<()> {
        self.readback().map(|_| ())
    }
    /// Independently re-read the held regular inode after verifying its
    /// identity, mode and exact original bytes. No pathname escapes.
    pub(super) fn readback(&self) -> R<Vec<u8>> {
        let dir = self.directory_file.metadata().map_err(|e| e.to_string())?;
        let named_dir = fs::symlink_metadata(self.directory.path()).map_err(|e| e.to_string())?;
        let held = self.file.metadata().map_err(|e| e.to_string())?;
        let named = fs::symlink_metadata(&self.path).map_err(|e| e.to_string())?;
        if !dir.is_dir()
            || !named_dir.is_dir()
            || dir.dev() != named_dir.dev()
            || dir.ino() != named_dir.ino()
            || named_dir.mode() & 0o7777 != 0o700
            || !held.is_file()
            || !named.is_file()
            || held.dev() != named.dev()
            || held.ino() != named.ino()
            || held.nlink() != 1
            || named.nlink() != 1
            || named.mode() & 0o7777 != 0o400
            || held.len() != self.bytes.len() as u64
            || held.len() == 0
            || held.len() > IMAGE_LIMIT
        {
            return Err(err("retained directory, inode, mode or length differs"));
        }
        let mut actual = vec![0; self.bytes.len()];
        std::os::unix::fs::FileExt::read_exact_at(&self.file, &mut actual, 0)
            .map_err(|e| e.to_string())?;
        if actual != self.bytes {
            return Err(err("retained original bytes changed"));
        }
        Ok(actual)
    }
    /// Immutable model-data artifact creation consumes the private held inode only
    /// after final independent whole-image readback and checked cleanup.
    #[cfg(any(
        feature = "own-o0-typed-mutation-model",
        feature = "own-o0-composed-ordinary-held-preflight",
        feature = "own-o0-typed-text-model"
    ))]
    pub(super) fn readback_and_close(self) -> R<ClosedTypedReadback> {
        let readback = self.readback()?;
        self.check()?;
        if readback != self.bytes {
            return Err(err("final whole image readback differs"));
        }
        let Self {
            directory,
            directory_file,
            file,
            bytes,
            ..
        } = self;
        drop(file);
        drop(directory_file);
        directory.close().map_err(|why| why.to_string())?;
        Ok(ClosedTypedReadback {
            bytes: bytes.into_boxed_slice(),
            readback: readback.into_boxed_slice(),
        })
    }

    /// Consume the original held inode only after an exact independent final
    /// readback; explicitly finish private-directory cleanup before returning
    /// model data. Shared legacy and Vector observation APIs are unchanged.
    #[cfg(feature = "own-o0-scoped-loan-model")]
    pub(super) fn readback_and_close_scoped(self) -> R<(Vec<u8>, Vec<u8>)> {
        let readback = self.readback()?;
        self.check()?;
        let Self {
            directory,
            directory_file,
            file,
            bytes,
            ..
        } = self;
        drop(file);
        drop(directory_file);
        directory
            .close()
            .map_err(|why| err(&format!("private directory cleanup: {why}")))?;
        Ok((bytes, readback))
    }

    pub(super) fn observe(
        &self,
        desc: &ComposedTypedFixturePlan,
        schedule: &[A],
    ) -> R<ComposedTypedObservation> {
        self.check()?;
        let result = model_closed_composed_typed_elf(&self.bytes, FUEL, desc, schedule);
        self.check()?;
        result
    }
}

#[cfg(feature = "own-o0-single-mixed-build")]
pub(super) mod mixed_build_stage;
