//! Private original File owner linkage. Fixed threshold/smoke tests and
//! separate feature-gated cap64 source-history model. No host paths, runtime
//! inputs, generated process, artifact or path publication.
use super::implicit_file_owner_reloc::Candidate;
#[cfg(test)]
use super::implicit_file_owner_threshold::{Case, Catalog};
#[cfg(test)]
use rable_semantics::model_linux_file_elf;
use std::{
    fs::{self, File, OpenOptions},
    os::unix::fs::{FileExt, MetadataExt, OpenOptionsExt, PermissionsExt},
    path::PathBuf,
};
type R<T> = Result<T, String>;
const IMAGE_LIMIT: u64 = 16 * 1024 * 1024;
const FUEL: u64 = 5_000_000;
fn err(s: &str) -> String {
    format!("implicit File O0 threshold link: {s}")
}
fn io(e: std::io::Error) -> String {
    e.to_string()
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Identity {
    dev: u64,
    ino: u64,
    uid: u32,
    mode: u32,
    links: u64,
    len: u64,
}
impl Identity {
    fn of(m: &fs::Metadata) -> Self {
        Self {
            dev: m.dev(),
            ino: m.ino(),
            uid: m.uid(),
            mode: m.mode(),
            links: m.nlink(),
            len: m.len(),
        }
    }
}
/// Exact compiler-linked original retained in a private directory, read-only
/// and lacking any process, permission transition or path getter API.
struct Retained {
    dir: tempfile::TempDir,
    held_dir: File,
    dir_id: Identity,
    file: File,
    path: PathBuf,
    id: Identity,
    bytes: Vec<u8>,
}
#[cfg(feature = "own-o0-file-buffer-model")]
struct ClosedReadback {
    bytes: Box<[u8]>,
    readback: Box<[u8]>,
}

impl Retained {
    fn link(c: &Candidate<'_>, runtime: &[u8]) -> R<Self> {
        c.validate_fixed_runtime(runtime)?;
        let dir = tempfile::Builder::new()
            .prefix("rable-own-implicit-file-threshold-")
            .permissions(fs::Permissions::from_mode(0o700))
            .tempdir()
            .map_err(io)?;
        let held_dir = OpenOptions::new()
            .read(true)
            .custom_flags(0o200000 | 0o400000)
            .open(dir.path())
            .map_err(io)?;
        let initial = Identity::of(&held_dir.metadata().map_err(io)?);
        if initial.mode & 0o7777 != 0o700
            || initial != Identity::of(&fs::symlink_metadata(dir.path()).map_err(io)?)
        {
            return Err(err("private directory identity differs"));
        }
        let path = dir.path().join("original");
        if !matches!(fs::symlink_metadata(&path),Err(e) if e.kind()==std::io::ErrorKind::NotFound) {
            return Err(err("linked output already present"));
        }
        crate::link_parts(c.object(), Some(runtime), None, &path)?;
        let file = OpenOptions::new()
            .read(true)
            .custom_flags(0o400000)
            .open(&path)
            .map_err(io)?;
        let metadata = file.metadata().map_err(io)?;
        if !metadata.is_file()
            || metadata.nlink() != 1
            || metadata.uid() != initial.uid
            || !(1..=IMAGE_LIMIT).contains(&metadata.len())
        {
            return Err(err("fixed original inode differs"));
        }
        file.set_permissions(fs::Permissions::from_mode(0o400))
            .map_err(io)?;
        let id = Identity::of(&file.metadata().map_err(io)?);
        let dir_id = Identity::of(&held_dir.metadata().map_err(io)?);
        if (dir_id.dev, dir_id.ino, dir_id.uid, dir_id.mode)
            != (initial.dev, initial.ino, initial.uid, initial.mode)
        {
            return Err(err("directory changed during link"));
        }
        let mut bytes = vec![0; id.len as usize];
        file.read_exact_at(&mut bytes, 0).map_err(io)?;
        let this = Self {
            dir,
            held_dir,
            dir_id,
            file,
            path,
            id,
            bytes,
        };
        this.check()?;
        c.bind_linked_image(&this.bytes)?;
        Ok(this)
    }
    fn check(&self) -> R<()> {
        let dir = self.held_dir.metadata().map_err(io)?;
        let named_dir = fs::symlink_metadata(self.dir.path()).map_err(io)?;
        let named = fs::symlink_metadata(&self.path).map_err(io)?;
        let held = self.file.metadata().map_err(io)?;
        if !dir.is_dir()
            || !named_dir.is_dir()
            || Identity::of(&dir) != self.dir_id
            || Identity::of(&named_dir) != self.dir_id
            || self.dir_id.mode & 0o7777 != 0o700
            || !held.is_file()
            || !named.is_file()
            || Identity::of(&held) != self.id
            || Identity::of(&named) != self.id
            || self.id.mode & 0o7777 != 0o400
            || self.id.links != 1
            || self.id.uid != self.dir_id.uid
            || self.id.len != self.bytes.len() as u64
        {
            return Err(err(
                "retained directory or original inode/mode/extent differs",
            ));
        }
        let mut actual = vec![0; self.bytes.len()];
        self.file.read_exact_at(&mut actual, 0).map_err(io)?;
        if actual != self.bytes {
            return Err(err("retained original bytes changed"));
        }
        let inventory = fs::read_dir(self.dir.path())
            .map_err(io)?
            .map(|e| e.map(|e| e.file_name()))
            .collect::<Result<std::collections::BTreeSet<_>, _>>()
            .map_err(io)?;
        if inventory != [std::ffi::OsString::from("original")].into() {
            return Err(err("retained private directory inventory differs"));
        }
        Ok(())
    }
    /// The exact same private linked original observed by the gate. The
    /// final independent readback must agree and cleanup must succeed
    /// before model data can leave. No path or launch capability escapes.
    #[cfg(feature = "own-o0-file-buffer-model")]
    fn readback_and_close(self) -> R<ClosedReadback> {
        self.check()?;
        let mut readback = vec![0; self.bytes.len()];
        self.file.read_exact_at(&mut readback, 0).map_err(io)?;
        self.check()?;
        if readback != self.bytes {
            return Err(err("final whole raw File image readback differs"));
        }
        let Self {
            dir,
            held_dir,
            file,
            bytes,
            ..
        } = self;
        drop(file);
        drop(held_dir);
        dir.close().map_err(io)?;
        Ok(ClosedReadback {
            bytes: bytes.into_boxed_slice(),
            readback: readback.into_boxed_slice(),
        })
    }
}
#[test]
fn actual_own_file_buffer_fixed_original_threshold_rows_no_launch() {
    let mut total = 0;
    let mut read_negative = false;
    let mut descriptor_negative = false;
    for (case, count) in Case::ALL.into_iter().zip([535, 535, 29, 2, 27]) {
        let proof = case.proof().unwrap();
        let catalog = Catalog::prepare(case, &proof).unwrap();
        let c = Candidate::build(&proof).unwrap();
        let config = c.config();
        let runtime = crate::buffer_link::compile_buffer_runtime_config(
            config.utf8,
            config.bulk,
            true,
            config.path_valid,
        )
        .unwrap();
        let retained = Retained::link(&c, &runtime).unwrap();
        let rows = catalog.rows(&proof).unwrap();
        assert_eq!(rows.len(), count);
        for row in rows {
            retained.check().unwrap();
            let actual = model_linux_file_elf(&retained.bytes, FUEL, row.policy).unwrap();
            row.compare(&actual).unwrap();
            let mut wrong = actual.clone();
            wrong.elf.exit_arg ^= 1 << 32;
            assert!(row.compare(&wrong).is_err());
            if !read_negative
                && let Some(read) = actual.read.as_ref()
                && !read.prefix_after.is_empty()
            {
                let mut wrong = actual.clone();
                wrong.read.as_mut().unwrap().prefix_after[0] ^= 1;
                assert!(row.compare(&wrong).is_err());
                read_negative = true;
            }
            if !descriptor_negative && actual.descriptors.len() >= 2 {
                let mut wrong = actual.clone();
                wrong.descriptors.remove(0);
                assert!(row.compare(&wrong).is_err());
                descriptor_negative = true;
            }
            retained.check().unwrap();
        }
        c.bind_linked_image(&retained.bytes).unwrap();
        eprintln!(
            "own O0 implicit File {case:?}: {} held linked bytes, {count} original fixed threshold/host rows",
            retained.bytes.len()
        );
        total += count;
    }
    assert_eq!(total, 1128);
    assert!(read_negative && descriptor_negative);
}

#[path = "implicit_file_descriptor_contract.rs"]
pub(super) mod descriptor_contract;
#[cfg(test)]
#[path = "implicit_file_owner_fixed_smoke.rs"]
mod fixed_smoke;
#[path = "implicit_file_owner_full_effects.rs"]
mod full_effects;

#[cfg(feature = "own-o0-file-buffer-model")]
pub use full_effects::{
    OwnO0FileBufferModelPolicy, OwnO0FileBufferModelReport, OwnO0PathValidFileBufferLinkedArtifact,
    OwnO0PathValidFileRuntimeCorrespondence, OwnO0RawFileBufferLinkedArtifact,
    OwnO0RawFileRuntimeCorrespondence, OwnO0Utf8FileBufferLinkedArtifact,
    OwnO0Utf8FileRuntimeCorrespondence, compile_experimental_own_path_valid_file_buffer_linked,
    compile_experimental_own_raw_file_buffer_linked,
    compile_experimental_own_utf8_file_buffer_linked, validate_experimental_own_file_buffer,
    validate_experimental_own_path_valid_file_buffer_runtime,
    validate_experimental_own_raw_file_buffer_runtime,
    validate_experimental_own_utf8_file_buffer_runtime,
};

#[cfg(feature = "own-o0-original-file-build-admission")]
pub use full_effects::{
    OwnO0OriginalFileAdmissionData, OwnO0OriginalFileAdmissionReport, OwnO0OriginalFileMode,
    capture_own_original_file_admission_data,
};

#[cfg(any(
    feature = "own-o0-original-file-build",
    feature = "own-o0-original-file-combined-build"
))]
pub(crate) use full_effects::FileBuildPayload;

#[cfg(feature = "own-o0-original-file-combined-build")]
pub use full_effects::{
    OwnO0OriginalCombinedFileBuildArtifact, prepare_own_original_combined_file_build,
};
#[cfg(feature = "own-o0-original-file-build")]
pub use full_effects::{OwnO0OriginalFileBuildArtifact, prepare_own_original_file_build};

#[cfg(feature = "own-o0-original-file-combined-model")]
pub use full_effects::{
    OwnO0OriginalCombinedFileModelData, OwnO0OriginalCombinedFileModelReport,
    capture_own_original_combined_file_model,
};
