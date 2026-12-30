//! Fixed no-launch retained original link + *threshold* comparison only.
//! No allocator schedule claim: the unchanged existing model has a maximum
//! successful mapping size, not independently selectable allocation replies.
use super::implicit_byte_owner_reloc::Candidate;
#[cfg(test)]
use super::implicit_byte_owner_threshold::{Case, Catalog, Policy};
#[cfg(test)]
use rable_semantics::{model_linux_byte_buffer_elf, model_linux_stdio_elf};
use std::{
    fs::{self, File, OpenOptions},
    os::unix::fs::{FileExt, MetadataExt, OpenOptionsExt, PermissionsExt},
    path::PathBuf,
};
type R<T> = Result<T, String>;
const IMAGE_LIMIT: u64 = 16 * 1024 * 1024;
const FUEL: u64 = 5_000_000;
fn err(s: &str) -> String {
    format!("implicit O0 threshold link: {s}")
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
impl Retained {
    fn link(c: &Candidate<'_>, buffer: Option<&[u8]>, io_runtime: Option<&[u8]>) -> R<Self> {
        c.validate_fixed_runtime(buffer, io_runtime)?;
        let dir = tempfile::Builder::new()
            .prefix("rable-own-implicit-threshold-")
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
        crate::link_parts(c.object(), buffer, io_runtime, &path)?;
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
}
#[test]
fn actual_own_o0_implicit_fixed_threshold_rows_no_launch() {
    let mut count = 0;
    for case in Case::ALL {
        let proof = case.proof().unwrap();
        let catalog = Catalog::prepare(case, &proof).unwrap();
        let c = Candidate::build(&proof).unwrap();
        let needs = c.needs();
        let buffer = needs
            .buffer
            .then(|| crate::buffer_link::compile_buffer_runtime(needs.utf8, needs.bulk))
            .transpose()
            .unwrap();
        let io_runtime = needs
            .io
            .then(crate::io_link::compile_runtime)
            .transpose()
            .unwrap();
        let retained = Retained::link(&c, buffer.as_deref(), io_runtime.as_deref()).unwrap();
        let rows = catalog.rows(&proof).unwrap();
        for row in rows {
            retained.check().unwrap();
            match row.policy {
                Policy::AllocatorThreshold(threshold) => {
                    let actual =
                        model_linux_byte_buffer_elf(&retained.bytes, FUEL, threshold).unwrap();
                    row.compare_allocator(&actual).unwrap();
                    let mut wrong = actual;
                    wrong.exit_arg ^= 1 << 32;
                    assert!(row.compare_allocator(&wrong).is_err());
                }
                Policy::Stdio(policy) => {
                    let actual = model_linux_stdio_elf(&retained.bytes, FUEL, policy).unwrap();
                    row.compare_stdio(&actual).unwrap();
                    let mut wrong = actual;
                    wrong.elf.exit_arg ^= 1 << 32;
                    assert!(row.compare_stdio(&wrong).is_err());
                }
            }
            retained.check().unwrap();
            count += 1;
        }
        c.bind_linked_image(&retained.bytes).unwrap();
        eprintln!(
            "own O0 implicit {case:?}: {} held linked bytes, {} deterministic threshold/stdio rows",
            retained.bytes.len(),
            rows.len()
        );
    }
    assert_eq!(count, 546);
}

#[cfg(test)]
#[path = "implicit_byte_owner_fixed_smoke.rs"]
mod fixed_smoke;
#[path = "implicit_byte_owner_full_effects.rs"]
pub(crate) mod full_effects;
