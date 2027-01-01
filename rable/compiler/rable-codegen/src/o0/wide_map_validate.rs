//! Linked own O0 Map private retained image. Original source, compiler-owned
//! tier-matched runtime, one retained non-executable inode across all source
//! proof and independent actual x86 model histories. Never launch an ELF.
#[cfg(test)]
use super::wide_map_abi::Proof;
use super::wide_map_reloc::WideMapObject;
#[cfg(test)]
use crate::buffer_link::{
    HeapMapRuntimeTier as Runtime, compile_heap_map_runtime_tier, compile_heap_set_runtime,
};
#[cfg(test)]
use object_reader::{Object, ObjectSection, ObjectSymbol, read::elf::ElfFile64};
#[cfg(test)]
use rable_logic::heap_map_proof;
use std::{
    fs::{self, File, OpenOptions},
    os::unix::fs::{FileExt, MetadataExt, OpenOptionsExt, PermissionsExt},
    path::PathBuf,
};
type R<T> = Result<T, String>;
fn err(s: &str) -> String {
    format!("own O0 retained Map actual: {s}")
}
fn io(e: std::io::Error) -> String {
    e.to_string()
}
const O_NOFOLLOW: i32 = 0o400000;
const O_DIRECTORY: i32 = 0o200000;
const IMAGE_LIMIT: u64 = 16 * 1024 * 1024;
pub(super) struct Retained {
    directory: tempfile::TempDir,
    dir: File,
    path: PathBuf,
    file: File,
    pub(super) bytes: Vec<u8>,
    id: (u64, u64, u32),
    dir_id: (u64, u64, u32),
}
impl Retained {
    pub(super) fn link(c: &WideMapObject<'_>, runtime: &[u8]) -> R<Self> {
        Self::link_in(c, runtime, None)
    }
    pub(super) fn link_in(
        c: &WideMapObject<'_>,
        runtime: &[u8],
        parent: Option<&std::path::Path>,
    ) -> R<Self> {
        c.validate_fixed_runtime(runtime)?;
        let mut builder = tempfile::Builder::new();
        builder.permissions(fs::Permissions::from_mode(0o700));
        let directory = match parent {
            Some(parent) => builder.tempdir_in(parent),
            None => builder.tempdir(),
        }
        .map_err(io)?;
        fs::set_permissions(directory.path(), fs::Permissions::from_mode(0o700)).map_err(io)?;
        let dir = OpenOptions::new()
            .read(true)
            .custom_flags(O_NOFOLLOW | O_DIRECTORY)
            .open(directory.path())
            .map_err(io)?;
        let path = directory.path().join("private-own-o0-wide-map-model");
        if !matches!(fs::symlink_metadata(&path),Err(e) if e.kind()==std::io::ErrorKind::NotFound) {
            return Err(err("unexpected existing output"));
        }
        crate::link_parts(c.object(), Some(runtime), None, &path)?;
        let file = OpenOptions::new()
            .read(true)
            .custom_flags(O_NOFOLLOW)
            .open(&path)
            .map_err(io)?;
        file.set_permissions(fs::Permissions::from_mode(0o400))
            .map_err(io)?;
        let m = file.metadata().map_err(io)?;
        let d = dir.metadata().map_err(io)?;
        if !m.is_file()
            || m.nlink() != 1
            || !(1..=IMAGE_LIMIT).contains(&m.len())
            || m.uid() != d.uid()
        {
            return Err(err("retained file extent/ownership differs"));
        }
        let mut bytes = vec![0; m.len() as usize];
        file.read_exact_at(&mut bytes, 0).map_err(io)?;
        c.bind_linked_image(&bytes)?;
        let a = Self {
            directory,
            dir,
            path,
            file,
            bytes,
            id: (m.dev(), m.ino(), m.uid()),
            dir_id: (d.dev(), d.ino(), d.uid()),
        };
        a.check()?;
        Ok(a)
    }
    pub(super) fn check(&self) -> R<()> {
        self.readback_mode(0o400, 1).map(|_| ())
    }
    fn readback_mode(&self, mode: u32, links: u64) -> R<Vec<u8>> {
        let named_dir = fs::symlink_metadata(self.directory.path()).map_err(io)?;
        let held_dir = self.dir.metadata().map_err(io)?;
        let named = fs::symlink_metadata(&self.path).map_err(io)?;
        let held = self.file.metadata().map_err(io)?;
        let exact_dir = |m: &fs::Metadata| {
            m.is_dir() && (m.dev(), m.ino(), m.uid()) == self.dir_id && m.mode() & 0o7777 == 0o700
        };
        let exact_file = |m: &fs::Metadata| {
            m.is_file()
                && (m.dev(), m.ino(), m.uid()) == self.id
                && m.mode() & 0o7777 == mode
                && m.nlink() == links
                && m.len() == self.bytes.len() as u64
        };
        if !exact_dir(&named_dir)
            || !exact_dir(&held_dir)
            || !exact_file(&named)
            || !exact_file(&held)
        {
            return Err(err("retained directory/inode/mode changed"));
        }
        let mut actual = vec![0; self.bytes.len()];
        self.file.read_exact_at(&mut actual, 0).map_err(io)?;
        if actual != self.bytes
            || !exact_file(&self.file.metadata().map_err(io)?)
            || !exact_file(&fs::symlink_metadata(&self.path).map_err(io)?)
            || !exact_dir(&self.dir.metadata().map_err(io)?)
            || !exact_dir(&fs::symlink_metadata(self.directory.path()).map_err(io)?)
        {
            return Err(err(
                "retained held original bytes or named identity changed",
            ));
        }
        Ok(actual)
    }
    #[cfg(any(
        feature = "own-o0-typed-heap-map-model",
        feature = "own-o0-legacy-map-model"
    ))]
    pub(super) fn finish(self) -> R<()> {
        self.finish_image().map(|_| ())
    }
    #[cfg(any(
        feature = "own-o0-typed-heap-map-model",
        feature = "own-o0-legacy-map-model"
    ))]
    pub(super) fn finish_image(self) -> R<(Vec<u8>, Vec<u8>)> {
        self.check()?;
        let readback = self.readback_mode(0o400, 1)?;
        self.check()?;
        if readback != self.bytes {
            return Err(err("final whole Map image readback differs"));
        }
        let Self {
            directory,
            file,
            dir,
            bytes,
            ..
        } = self;
        drop(file);
        drop(dir);
        directory.close().map_err(io)?;
        Ok((bytes, readback))
    }
    /// Internal heap-map profile only. The caller must complete its original
    /// proof/decoded replay on this very held file first. No additional image
    /// or caller bytes are accepted. Final hard link never overwrites an
    /// existing directory entry, even a dangling symlink.
    #[cfg(feature = "own-o0-heap-map-profile")]
    pub(super) fn publish_profile(self, output: &std::path::Path) -> R<()> {
        self.check()?;
        if self.directory.path().parent() != output.parent() {
            return Err(err(
                "profile destination is not the held link's original parent",
            ));
        }
        self.file
            .set_permissions(fs::Permissions::from_mode(0o500))
            .map_err(io)?;
        let parent = output.parent().ok_or("profile output parent absent")?;
        let held_parent = OpenOptions::new()
            .read(true)
            .custom_flags(O_NOFOLLOW | O_DIRECTORY)
            .open(parent)
            .map_err(io)?;
        self.readback_mode(0o500, 1)?;
        let parent_metadata = held_parent.metadata().map_err(io)?;
        let named_parent = fs::symlink_metadata(parent).map_err(io)?;
        if !parent_metadata.is_dir()
            || !named_parent.is_dir()
            || (parent_metadata.dev(), parent_metadata.ino())
                != (named_parent.dev(), named_parent.ino())
            || parent_metadata.dev() != self.id.0
            || fs::canonicalize(parent).map_err(io)? != parent
        {
            return Err(err("profile destination parent identity differs"));
        }
        // The atomic link itself is the commit boundary. A pathname lookup
        // after successful publication could fail despite installing output.
        // Use the already observed descriptor, not a replaceable staging
        // pathname, and never perform a fallible operation after success.
        install_profile_inode(&self.file, &held_parent, output)
    }
    #[cfg(test)]
    fn check_mutations(&self, c: &WideMapObject<'_>) -> R<()> {
        let file = ElfFile64::<object_reader::Endianness>::parse(self.bytes.as_slice())
            .map_err(|why| err(&why.to_string()))?;
        let symbol_range = |name: &str| -> R<(usize, usize)> {
            let mut found = file.symbols().filter(|s| s.name() == Ok(name));
            let s = found
                .next()
                .ok_or_else(|| err("linked mutation symbol absent"))?;
            if found.next().is_some() {
                return Err(err("duplicate linked mutation symbol"));
            }
            let sec = file
                .section_by_index(
                    s.section_index()
                        .ok_or_else(|| err("linked mutation section absent"))?,
                )
                .map_err(|why| err(&why.to_string()))?;
            let (offset, len) = sec
                .file_range()
                .ok_or_else(|| err("linked mutation file range absent"))?;
            let delta = s
                .address()
                .checked_sub(sec.address())
                .ok_or_else(|| err("linked mutation offset underflow"))?;
            if delta.checked_add(s.size()).is_none_or(|n| n > len) {
                return Err(err("linked symbol exceeds section"));
            }
            let start = offset
                .checked_add(delta)
                .ok_or_else(|| err("linked symbol file offset overflow"))?;
            let end = start
                .checked_add(s.size())
                .ok_or_else(|| err("linked symbol end overflow"))?;
            if end > self.bytes.len() as u64 || start == end {
                return Err(err("linked symbol outside image"));
            }
            Ok((start as usize, end as usize))
        };
        let (start, end) = symbol_range("rable_main")?;
        let first = c
            .emission()
            .relocations()
            .first()
            .ok_or_else(|| err("actual E8 absent"))?;
        let field = start
            .checked_add(first.opcode_offset + 1)
            .ok_or_else(|| err("mutation call offset overflow"))?;
        if field >= end {
            return Err(err("mutated call outside caller"));
        }
        let (startup, _) = symbol_range("_start")?;
        let mut indices = vec![start, field, startup + 8];
        if let Some(marker) = c.runtime().marker {
            let (a, b) = symbol_range("rable_map_tier")?;
            if b - a != 8 || self.bytes[a..b] != marker.to_le_bytes() {
                return Err(err("actual runtime tier marker differs"));
            }
            indices.push(a);
        }
        if let Some(call) = c.emission().relocations().iter().find(|r| {
            r.payload_kind
                .is_some_and(|k| k != rable_mir::typed_map_scalar::ScalarKind::U64)
        }) {
            let bound = start
                .checked_add(call.return_offset + 21 + 8)
                .ok_or_else(|| err("typed guard mutation overflow"))?;
            if bound >= end {
                return Err(err("typed guard mutation outside caller"));
            }
            indices.push(bound);
        }
        for at in indices {
            let mut altered = self.bytes.clone();
            altered[at] ^= 1;
            if c.bind_linked_image(&altered).is_ok() {
                return Err(err("mutated actual linked caller/tier marker accepted"));
            }
        }
        self.check()
    }
}
/// Linux-only link of the exact held inode to one basename in the held
/// destination parent. Like the original no-clobber publication, this is
/// not a defence against a same-uid process changing the owner's storage.
#[cfg(feature = "own-o0-heap-map-profile")]
fn install_profile_inode(image: &File, parent: &File, output: &std::path::Path) -> R<()> {
    use std::ffi::{CString, c_char, c_int};
    use std::os::{fd::AsRawFd, unix::ffi::OsStrExt};
    let name = output.file_name().ok_or("profile output basename absent")?;
    let leaf = CString::new(name.as_bytes()).map_err(|_| err("invalid profile basename"))?;
    let source = CString::new(format!("/proc/self/fd/{}", image.as_raw_fd()))
        .map_err(|_| err("invalid held profile descriptor path"))?;
    unsafe extern "C" {
        fn linkat(
            oldfd: c_int,
            oldpath: *const c_char,
            newfd: c_int,
            newpath: *const c_char,
            flags: c_int,
        ) -> c_int;
    }
    // SAFETY: Linux linkat uses the held source descriptor's procfs
    // symlink with AT_SYMLINK_FOLLOW; destination is one NUL-terminated
    // basename relative to the live held parent fd. It is no-replace.
    if unsafe {
        linkat(
            -100,
            source.as_ptr(),
            parent.as_raw_fd(),
            leaf.as_ptr(),
            0x400,
        )
    } != 0
    {
        return Err(format!(
            "cannot publish {}: {}",
            output.display(),
            std::io::Error::last_os_error()
        ));
    }
    Ok(())
}
#[test]
fn exact_own_o0_wide_map_all_original_tiered_and_typed_linked_histories_without_launch() {
    use crate::{
        heap_map_gate::{check_own_fixed_wide_map, own_wide_map_catalog},
        typed_heap_map_gate::{check_own_fixed_typed_map, own_typed_map_catalog},
    };
    let runtimes = [
        Runtime::Slots8,
        Runtime::Slots16,
        Runtime::Slots64,
        Runtime::Slots256,
        Runtime::Slots4096,
    ]
    .map(|tier| (tier, compile_heap_map_runtime_tier(tier).unwrap()));
    let set = compile_heap_set_runtime().unwrap();
    let mut total = 0;
    let mut normal = vec![];
    for (name, src, tier, n, exit) in own_wide_map_catalog() {
        let proof = heap_map_proof::verify_with_tier(src, tier).unwrap();
        let candidate = WideMapObject::build(Proof::Legacy(&proof)).unwrap();
        let runtime = &runtimes
            .iter()
            .find(|(t, _)| *t == candidate.runtime().tier)
            .unwrap()
            .1;
        let wrong = &runtimes
            .iter()
            .find(|(t, _)| *t != candidate.runtime().tier)
            .unwrap()
            .1;
        assert!(candidate.validate_fixed_runtime(wrong).is_err());
        assert!(candidate.validate_fixed_runtime(&set).is_err());
        let retained = Retained::link(&candidate, runtime).unwrap();
        let plan = candidate.bind_linked_image(&retained.bytes).unwrap();
        assert_eq!(plan, candidate.observer());
        let (count, status) =
            check_own_fixed_wide_map(&proof, &retained.bytes, plan, || retained.check())
                .unwrap_or_else(|e| panic!("{name}: {e}"));
        assert_eq!((count, status), (n, exit));
        retained.check_mutations(&candidate).unwrap();
        total += count;
        normal.push(status);
        eprintln!(
            "own wide Map {name}: {count} histories, normal {status}, retained {} bytes",
            retained.bytes.len()
        );
    }
    assert_eq!(total, 143);
    for (name, src, n, exit) in own_typed_map_catalog() {
        let proof = heap_map_proof::verify_typed(src).unwrap();
        let candidate = WideMapObject::build(Proof::Typed(&proof)).unwrap();
        assert_eq!(candidate.runtime().tier, Runtime::Slots8);
        assert!(candidate.validate_fixed_runtime(&runtimes[1].1).is_err());
        assert!(candidate.validate_fixed_runtime(&set).is_err());
        let retained = Retained::link(&candidate, &runtimes[0].1).unwrap();
        let plan = candidate.bind_linked_image(&retained.bytes).unwrap();
        let (count, status) =
            check_own_fixed_typed_map(&proof, &retained.bytes, plan, || retained.check())
                .unwrap_or_else(|e| panic!("{name}: {e}"));
        assert_eq!((count, status), (n, exit));
        retained.check_mutations(&candidate).unwrap();
        total += count;
        normal.push(status);
        eprintln!(
            "own typed Map {name}: {count} histories, normal {status}, retained {} bytes",
            retained.bytes.len()
        );
    }
    assert_eq!(total, 173);
    assert_eq!(
        normal,
        [93, 41, 0, 81, 116, 211, 77, 105, 77, 1, 1, 77, 0, 1, 73]
    );
}

#[cfg(all(test, target_os = "linux", target_arch = "x86_64"))]
#[path = "wide_map_fixed_smoke.rs"]
mod fixed_smoke;

#[cfg(all(test, feature = "own-o0-heap-map-profile"))]
mod profile_tests;
