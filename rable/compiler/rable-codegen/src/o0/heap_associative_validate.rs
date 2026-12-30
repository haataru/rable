//! Independent linked own O0 associative private retained image.
//! Compiler-owned unchanged runtime, exact linker bytes, old model/reference
//! all histories. Retained data has no executable permission or process API.
use super::heap_associative_reloc::HeapAssociativeObject;
#[cfg(test)]
use super::{asm::heap_associative::ObserverPlan, heap_associative_lower::SourceProof};
#[cfg(test)]
use object_reader::{Object, ObjectSection, ObjectSymbol, read::elf::ElfFile64};
#[cfg(test)]
use rable_logic::heap_map_proof;
use std::{
    fs::{self, File, OpenOptions},
    os::unix::fs::{FileExt, MetadataExt, OpenOptionsExt, PermissionsExt},
    path::PathBuf,
};
#[cfg(test)]
const MAP: [(&str, &str, usize, u8); 4] = [
    (
        "collision",
        include_str!("../heap_map_gate_fixtures/collision_rehash.rb"),
        15,
        93,
    ),
    (
        "peer",
        include_str!("../heap_map_gate_fixtures/peer_move.rb"),
        15,
        41,
    ),
    (
        "noop",
        include_str!("../heap_map_gate_fixtures/zero_and_noop.rb"),
        7,
        0,
    ),
    (
        "full",
        include_str!("../heap_map_gate_fixtures/full_probe_hole.rb"),
        15,
        81,
    ),
];
#[cfg(test)]
const SET: [(&str, &str); 2] = [
    (
        "collision",
        include_str!("../heap_map_gate_fixtures/set_i16_bool_collision.rb"),
    ),
    (
        "refill",
        include_str!("../heap_map_gate_fixtures/set_u8_u64_refill.rb"),
    ),
];
const O_NOFOLLOW: i32 = 0o400000;
const O_DIRECTORY: i32 = 0o200000;
const IMAGE_LIMIT: u64 = 16 * 1024 * 1024;
type R<T> = Result<T, String>;
fn err(s: &str) -> String {
    format!("own O0 heap associative actual: {s}")
}
fn io(e: std::io::Error) -> String {
    e.to_string()
}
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
    pub(super) fn link(c: &HeapAssociativeObject<'_>, runtime: &[u8]) -> R<Self> {
        c.validate_fixed_runtime(runtime)?;
        let directory = tempfile::Builder::new()
            .permissions(fs::Permissions::from_mode(0o700))
            .tempdir()
            .map_err(io)?;
        let dir = OpenOptions::new()
            .read(true)
            .custom_flags(O_NOFOLLOW | O_DIRECTORY)
            .open(directory.path())
            .map_err(io)?;
        let path = directory.path().join("private-own-o0-associative-model");
        if !matches!(fs::symlink_metadata(&path), Err(e) if e.kind()==std::io::ErrorKind::NotFound)
        {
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
            return Err(err("original retained file extent/ownership differs"));
        }
        let mut bytes = vec![0; m.len() as usize];
        file.read_exact_at(&mut bytes, 0).map_err(io)?;
        c.bind_linked_image(&bytes)?;
        let retained = Self {
            directory,
            dir,
            path,
            file,
            bytes,
            id: (m.dev(), m.ino(), m.uid()),
            dir_id: (d.dev(), d.ino(), d.uid()),
        };
        retained.check()?;
        Ok(retained)
    }
    pub(super) fn check(&self) -> R<()> {
        self.readback().map(|_| ())
    }
    fn readback(&self) -> R<Vec<u8>> {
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
                && m.mode() & 0o7777 == 0o400
                && m.nlink() == 1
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
            return Err(err("retained original bytes or named identity changed"));
        }
        Ok(actual)
    }
    #[cfg(feature = "own-o0-typed-heap-set-model")]
    pub(super) fn finish(self) -> R<()> {
        self.finish_image().map(|_| ())
    }
    #[cfg(feature = "own-o0-typed-heap-set-model")]
    pub(super) fn finish_image(self) -> R<(Vec<u8>, Vec<u8>)> {
        self.check()?;
        let readback = self.readback()?;
        self.check()?;
        if readback != self.bytes {
            return Err(err("final whole associative image readback differs"));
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
    #[cfg(test)]
    fn check_mutation_refusal(&self, c: &HeapAssociativeObject<'_>) -> R<()> {
        let f = ElfFile64::<object_reader::Endianness>::parse(&*self.bytes)
            .map_err(|why| why.to_string())?;
        let main = f
            .symbols()
            .find(|s| s.name() == Ok("rable_main"))
            .ok_or_else(|| err("linked main absent"))?;
        let sec = f
            .section_by_index(
                main.section_index()
                    .ok_or_else(|| err("linked main section absent"))?,
            )
            .map_err(|why| why.to_string())?;
        let (file_offset, file_len) = sec
            .file_range()
            .ok_or_else(|| err("linked main file extent absent"))?;
        let start = usize::try_from(file_offset + main.address() - sec.address())
            .map_err(|_| err("linked main file offset"))?;
        let call = c
            .emission()
            .relocations()
            .first()
            .ok_or_else(|| err("linked real call absent"))?;
        for at in [start, start + call.opcode_offset + 1] {
            if at as u64 >= file_offset + file_len {
                return Err(err("mutation offset outside bound"));
            }
            let mut changed = self.bytes.clone();
            changed[at] ^= 1;
            if c.bind_linked_image(&changed).is_ok() {
                return Err(err("changed linked original admitted"));
            }
        }
        self.check()
    }
}
#[test]
fn exact_own_o0_map_and_set_all_eighty_two_linked_histories_without_launch() {
    let map_runtime = crate::buffer_link::compile_heap_map_runtime().unwrap();
    let set_runtime = crate::buffer_link::compile_heap_set_runtime().unwrap();
    let mut total = 0;
    let mut normal = vec![];
    for (name, src, n, exit) in MAP {
        let proof = heap_map_proof::verify(src).unwrap();
        let candidate = HeapAssociativeObject::build(SourceProof::Map(&proof)).unwrap();
        assert!(candidate.validate_fixed_runtime(&set_runtime).is_err());
        let retained = Retained::link(&candidate, &map_runtime).unwrap();
        let ObserverPlan::Map(plan) = candidate.bind_linked_image(&retained.bytes).unwrap() else {
            panic!("own Map descriptor expected");
        };
        let (histories, status) =
            crate::heap_map_gate::check_own_fixed_map(&proof, &retained.bytes, plan, || {
                retained.check()
            })
            .unwrap();
        assert_eq!((histories, status), (n, exit));
        retained.check_mutation_refusal(&candidate).unwrap();
        total += histories;
        normal.push(status);
        eprintln!(
            "own O0 Map {name}: {} exact linked bytes, {histories} histories, normal {status}",
            retained.bytes.len()
        );
    }
    for (name, src) in SET {
        let proof = heap_map_proof::verify_set(src).unwrap();
        let candidate = HeapAssociativeObject::build(SourceProof::Set(&proof)).unwrap();
        assert!(candidate.validate_fixed_runtime(&map_runtime).is_err());
        let retained = Retained::link(&candidate, &set_runtime).unwrap();
        let ObserverPlan::Set(plan) = candidate.bind_linked_image(&retained.bytes).unwrap() else {
            panic!("own Set descriptor expected");
        };
        let (histories, status) =
            crate::heap_set_gate::check_own_fixed_set(&proof, &retained.bytes, plan, || {
                retained.check()
            })
            .unwrap();
        assert_eq!((histories, status), (15, 1));
        retained.check_mutation_refusal(&candidate).unwrap();
        total += histories;
        normal.push(status);
        eprintln!(
            "own O0 Set {name}: {} exact linked bytes, {histories} histories, normal {status}",
            retained.bytes.len()
        );
    }
    assert_eq!(total, 82);
    assert_eq!(normal, [93, 41, 0, 81, 1, 1]);
}

#[cfg(test)]
#[path = "heap_associative_fixed_smoke.rs"]
mod fixed_smoke;
