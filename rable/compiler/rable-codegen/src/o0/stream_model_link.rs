//! Private model-only linked image binding for the exact Stream13 object.
//! Existing fixed startup and byte runtime only. Source preparation here does
//! not create a native-ready marker or a decoded-success witness. The same
//! CPU repeated/nested watcher is still the separate admission gate.
use super::{
    stream_combined_manifest::{Binding, Identity, Manifest},
    stream_object::Candidate as ObjectCandidate,
};
use cranelift_object::object::{
    Architecture, Object, ObjectKind, ObjectSection, ObjectSymbol, SectionKind, SymbolFlags,
    SymbolKind, read::elf::ElfFile64,
};
use rable_logic::VerifiedStreamTransition;
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    os::unix::fs::{FileExt, MetadataExt, PermissionsExt},
    path::{Path, PathBuf},
};

type R<T> = Result<T, String>;
fn err(reason: &str) -> String {
    format!("private Stream13 retained model link: {reason}")
}
const MAX_IMAGE: u64 = 16 * 1024 * 1024;
const STARTUP: &[u8] = &[
    0xe8, 0, 0, 0, 0, 0x48, 0x89, 0xc7, 0xb8, 0x3c, 0, 0, 0, 0x0f, 0x05, 0x0f, 0x0b,
];

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Range {
    pub(super) start: u64,
    pub(super) end: u64,
}
impl Range {
    fn new(start: u64, size: u64) -> R<Self> {
        if size == 0 {
            return Err(err("zero function size"));
        }
        Ok(Self {
            start,
            end: start
                .checked_add(size)
                .ok_or_else(|| err("linked function address overflow"))?,
        })
    }
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct BindingPlan {
    pub(super) startup: Range,
    pub(super) functions: BTreeMap<Identity, Range>,
}
fn rel32(bytes: &[u8], opcode: usize, address: u64, target: u64) -> R<()> {
    let next = opcode
        .checked_add(5)
        .ok_or_else(|| err("linked call extent overflow"))?;
    let machine = bytes
        .get(opcode..next)
        .ok_or_else(|| err("linked call outside function"))?;
    if machine[0] != 0xe8 {
        return Err(err("linked call is not exact E8"));
    }
    let disp = i32::from_le_bytes(
        machine[1..]
            .try_into()
            .map_err(|_| err("linked rel32 extent"))?,
    );
    let actual = address
        .checked_add(next as u64)
        .and_then(|ret| ret.checked_add_signed(i64::from(disp)))
        .ok_or_else(|| err("linked call target overflow"))?;
    if actual != target {
        return Err(err("linked direct call target differs"));
    }
    Ok(())
}
fn bind_start(bytes: &[u8], range: Range, main: Range) -> R<()> {
    if bytes.len() != STARTUP.len() || range.end - range.start != STARTUP.len() as u64 {
        return Err(err("fixed startup range differs"));
    }
    rel32(bytes, 0, range.start, main.start)?;
    let mut expected = STARTUP.to_vec();
    expected[1..5].copy_from_slice(&bytes[1..5]);
    if bytes != expected {
        return Err(err("actual fixed startup bytes differ"));
    }
    Ok(())
}
fn function<'a>(
    image: &ElfFile64<'a, cranelift_object::object::Endianness>,
    name: &str,
    global: bool,
) -> R<(Range, &'a [u8])> {
    let mut syms = image.symbols().filter(|s| s.name() == Ok(name));
    let s = syms
        .next()
        .ok_or_else(|| err("exact linked function symbol absent"))?;
    let info = if global { 0x12 } else { 2 };
    if syms.next().is_some()
        || !s.is_definition()
        || s.is_global() != global
        || s.kind() != SymbolKind::Text
        || s.is_weak()
        || s.flags()
            != (SymbolFlags::Elf {
                st_info: info,
                st_other: 0,
            })
    {
        return Err(err(
            "exact linked local/global function symbol binding differs",
        ));
    }
    let section = image
        .section_by_index(
            s.section_index()
                .ok_or_else(|| err("linked function section absent"))?,
        )
        .map_err(|why| why.to_string())?;
    if section.kind() != SectionKind::Text {
        return Err(err("linked function outside text"));
    }
    let bytes = section
        .data_range(s.address(), s.size())
        .map_err(|why| why.to_string())?
        .ok_or_else(|| err("linked function outside section"))?;
    let range = Range::new(s.address(), s.size())?;
    if range.end - range.start != bytes.len() as u64 {
        return Err(err("linked function range differs from readback"));
    }
    Ok((range, bytes))
}
fn runtime_text(runtime: &[u8]) -> R<BTreeMap<Identity, Vec<u8>>> {
    let names = BTreeSet::from([
        super::stream_link_plan::READ,
        super::stream_link_plan::WRITE,
    ]);
    crate::buffer_link::validate_object(runtime, &BTreeSet::new(), &names)?;
    let file = ElfFile64::<cranelift_object::object::Endianness>::parse(runtime)
        .map_err(|why| why.to_string())?;
    let mut result = BTreeMap::new();
    for (id, name) in [
        (Identity::Read, super::stream_link_plan::READ),
        (Identity::Write, super::stream_link_plan::WRITE),
    ] {
        let (range, bytes) = function(&file, name, true)?;
        let symbol = file
            .symbols()
            .find(|s| s.name() == Ok(name))
            .ok_or_else(|| err("runtime symbol absent"))?;
        let section = file
            .section_by_index(
                symbol
                    .section_index()
                    .ok_or_else(|| err("runtime text section absent"))?,
            )
            .map_err(|why| why.to_string())?;
        let base = range
            .start
            .checked_sub(section.address())
            .ok_or_else(|| err("runtime symbol section base underflow"))?;
        let end = base
            .checked_add(bytes.len() as u64)
            .ok_or_else(|| err("runtime symbol section extent overflow"))?;
        if section
            .relocations()
            .any(|(offset, _)| offset >= base && offset < end)
        {
            return Err(err("fixed byte runtime has unexpected text relocation"));
        }
        result.insert(id, bytes.to_vec());
    }
    Ok(result)
}
fn bind_linked(
    bytes: &[u8],
    manifest: &Manifest<'_>,
    runtime: &BTreeMap<Identity, Vec<u8>>,
) -> R<BindingPlan> {
    if bytes.len() as u64 > MAX_IMAGE {
        return Err(err("linked image exceeds original model byte budget"));
    }
    let file = ElfFile64::<cranelift_object::object::Endianness>::parse(bytes)
        .map_err(|why| why.to_string())?;
    if file.kind() != ObjectKind::Executable
        || file.architecture() != Architecture::X86_64
        || !file.is_64()
        || !file.is_little_endian()
        || file.dynamic_symbols().next().is_some()
        || [".interp", ".dynamic", ".dynsym", ".dynstr"]
            .iter()
            .any(|name| file.section_by_name(name).is_some())
        || file.sections().any(|s| s.relocations().next().is_some())
    {
        return Err(err("linked static executable envelope differs"));
    }
    let (startup, start_bytes) = function(&file, "_start", true)?;
    if file.entry() != startup.start {
        return Err(err("linked ELF entry differs from fixed startup"));
    }
    let mut functions = BTreeMap::new();
    let mut actual = BTreeMap::new();
    let mut names = BTreeSet::from(["_start"]);
    for sym in &manifest.symbols {
        let (range, body) = function(&file, &sym.name, sym.binding != Binding::LocalFunction)?;
        if sym.binding == Binding::RuntimeImport {
            if runtime.get(&sym.identity).map(Vec::as_slice) != Some(body) {
                return Err(err("linked fixed runtime bytes differ"));
            }
        } else if body.len() != sym.bytes {
            return Err(err("linked original caller/helper extent differs"));
        }
        if functions.insert(sym.identity, range).is_some()
            || actual.insert(sym.identity, body).is_some()
            || !names.insert(sym.name.as_str())
        {
            return Err(err("duplicate exact linked function identity"));
        }
    }
    if runtime.len() != 2
        || !runtime.contains_key(&Identity::Read)
        || !runtime.contains_key(&Identity::Write)
    {
        return Err(err("linked fixed runtime symbol inventory differs"));
    }
    // Reject unexpected function definitions or undefined imports while
    // accepting original linker data markers/file/section symbols.
    for s in file.symbols() {
        let name = s.name().map_err(|why| why.to_string())?;
        if s.is_weak()
            || (s.is_undefined() && !name.is_empty())
            || (s.kind() == SymbolKind::Text && s.is_definition() && !names.contains(name))
        {
            return Err(err("linked unexpected function/import or weak symbol"));
        }
    }
    let mut ranges = functions
        .values()
        .copied()
        .chain([startup])
        .collect::<Vec<_>>();
    ranges.sort_by_key(|r| r.start);
    if ranges.windows(2).any(|p| p[0].end > p[1].start) {
        return Err(err("linked exact function ranges alias"));
    }
    bind_start(start_bytes, startup, functions[&Identity::Caller])?;
    for sym in &manifest.symbols {
        let Some(base) = sym.offset else { continue };
        let original = manifest
            .text
            .get(
                base..base
                    .checked_add(sym.bytes)
                    .ok_or_else(|| err("original function extent overflow"))?,
            )
            .ok_or_else(|| err("original function outside text"))?;
        let actual_bytes = actual[&sym.identity];
        let mut expected = original.to_vec();
        let range = functions[&sym.identity];
        for r in manifest
            .relocations
            .iter()
            .filter(|r| r.owner == sym.identity)
        {
            if r.displacement != base + r.opcode_in_body + 1
                || r.addend != -4
                || original.get(r.opcode_in_body..r.opcode_in_body + 5) != Some(&[0xe8, 0, 0, 0, 0])
            {
                return Err(err("original exact E8 relocation differs"));
            }
            let target = functions
                .get(&r.target)
                .ok_or_else(|| err("linked relocation target symbol absent"))?;
            rel32(actual_bytes, r.opcode_in_body, range.start, target.start)?;
            let d = r.opcode_in_body + 1..r.opcode_in_body + 5;
            expected[d.clone()].copy_from_slice(&actual_bytes[d]);
        }
        if actual_bytes != expected {
            return Err(err(
                "linked original function bytes differ outside direct call relocations",
            ));
        }
    }
    Ok(BindingPlan { startup, functions })
}

struct HeldImage {
    directory: tempfile::TempDir,
    path: PathBuf,
    file: fs::File,
    device: u64,
    inode: u64,
    bytes: Vec<u8>,
}
fn read_held(file: &fs::File) -> R<Vec<u8>> {
    let before = file.metadata().map_err(|why| why.to_string())?;
    if !before.is_file() || before.len() == 0 || before.len() > MAX_IMAGE {
        return Err(err("held candidate outside image bound"));
    }
    let mut bytes = vec![0; before.len() as usize];
    let mut filled = 0;
    while filled < bytes.len() {
        let n = file
            .read_at(&mut bytes[filled..], filled as u64)
            .map_err(|why| why.to_string())?;
        if n == 0 {
            return Err(err("held candidate truncated during read"));
        }
        filled = filled
            .checked_add(n)
            .ok_or_else(|| err("held candidate read length overflow"))?;
    }
    let after = file.metadata().map_err(|why| why.to_string())?;
    if after.len() != before.len() || after.dev() != before.dev() || after.ino() != before.ino() {
        return Err(err("held candidate changed during read"));
    }
    Ok(bytes)
}
impl HeldImage {
    fn hold(directory: tempfile::TempDir, output: &Path) -> R<Self> {
        let meta = fs::symlink_metadata(output).map_err(|why| why.to_string())?;
        if !meta.is_file() {
            return Err(err("own linked output not regular file"));
        }
        let file = fs::File::open(output).map_err(|why| why.to_string())?;
        let observed = file.metadata().map_err(|why| why.to_string())?;
        if !observed.is_file() || meta.dev() != observed.dev() || meta.ino() != observed.ino() {
            return Err(err("own linked output identity changed"));
        }
        file.set_permissions(fs::Permissions::from_mode(0o400))
            .map_err(|why| why.to_string())?;
        let path = fs::canonicalize(output).map_err(|why| why.to_string())?;
        let bytes = read_held(&file)?;
        let held = Self {
            directory,
            path,
            file,
            device: observed.dev(),
            inode: observed.ino(),
            bytes,
        };
        held.check()?;
        Ok(held)
    }
    fn check(&self) -> R<()> {
        let path_meta = fs::symlink_metadata(&self.path).map_err(|why| why.to_string())?;
        let held_meta = self.file.metadata().map_err(|why| why.to_string())?;
        for m in [path_meta, held_meta] {
            if !m.is_file()
                || m.dev() != self.device
                || m.ino() != self.inode
                || m.permissions().mode() & 0o7777 != 0o400
                || m.len() != self.bytes.len() as u64
            {
                return Err(err("retained exact model-only inode or mode differs"));
            }
        }
        if fs::canonicalize(&self.path).map_err(|why| why.to_string())? != self.path
            || self.path.parent()
                != Some(
                    fs::canonicalize(self.directory.path())
                        .map_err(|why| why.to_string())?
                        .as_path(),
                )
            || read_held(&self.file)? != self.bytes
        {
            return Err(err("retained exact model-only image/path differs"));
        }
        Ok(())
    }
}
/// Model-only linked candidate. Construction remains private until the
/// independent repeated+nested watcher adapter is wired. There is deliberately
/// no method exposing a filesystem path or allowing executable mode.
pub(super) struct Candidate<'p> {
    object: ObjectCandidate<'p>,
    runtime: BTreeMap<Identity, Vec<u8>>,
    held: HeldImage,
    binding: BindingPlan,
}
impl<'p> Candidate<'p> {
    fn link_model_only(
        proof: &'p VerifiedStreamTransition,
        authority: WatchAuthority<'p>,
    ) -> R<Self> {
        if !std::ptr::eq(authority.proof, proof) {
            return Err(err("detached original watch authority"));
        }
        let object = ObjectCandidate::build(proof)?;
        object.recheck()?;
        let recipe = object.recipe();
        if recipe.startup != crate::START
            || recipe.imports != crate::io_link::IO_FUNCTIONS
            || recipe.global_entry != super::stream_link_plan::CALLER
            || recipe.private_output != "model-only-own-stream13"
        {
            return Err(err("exact fixed link recipe differs"));
        }
        let support = crate::io_link::compile_runtime()?;
        let runtime = runtime_text(&support)?;
        let directory = tempfile::tempdir().map_err(|why| why.to_string())?;
        let output = directory.path().join(recipe.private_output);
        // Existing compiler-owned assembler/linker flow only; no generated
        // process launch. No alternative runtime/Cranelift body fallback.
        crate::link_parts(object.object(), None, Some(&support), &output)?;
        let held = HeldImage::hold(directory, &output)?;
        let binding = bind_linked(&held.bytes, object.manifest(), &runtime)?;
        object.recheck()?;
        let candidate = Self {
            object,
            runtime,
            held,
            binding,
        };
        candidate.check_bytes()?;
        Ok(candidate)
    }
    fn check_bytes(&self) -> R<()> {
        self.held.check()?;
        if bind_linked(&self.held.bytes, self.object.manifest(), &self.runtime)? != self.binding {
            return Err(err("retained linked function binding differs"));
        }
        Ok(())
    }
    pub(super) fn require_independent_watch(&self) -> R<()> {
        self.check_bytes()?;
        Err(err(
            "independent Stream13 repeated+nested same-CPU watch unavailable",
        ))
    }
}
/// No constructor can currently supply this exact proof-bound watch authority.
/// The independent source/CPU adapter must be complete before this gate is
/// changed; until then no model-only linker invocation is reachable here.
struct WatchAuthority<'p> {
    proof: &'p VerifiedStreamTransition,
}
fn require_watch_authority(_proof: &VerifiedStreamTransition) -> R<WatchAuthority<'_>> {
    Err(err(
        "independent Stream13 repeated+nested same-CPU watch unavailable",
    ))
}
pub(super) fn prepare(proof: &VerifiedStreamTransition) -> R<Candidate<'_>> {
    let authority = require_watch_authority(proof)?;
    let candidate = Candidate::link_model_only(proof, authority)?;
    candidate.require_independent_watch()?;
    Ok(candidate)
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::verify_pure_stream_transition;
    use rable_mir::{RawModuleUnit, pure_stream_transition};
    const SOURCE: &str = r#"
struct State{count:u8,tag:i8,small:i16,medium:i32,wide:i64,mark:u16,top:u64,flag:bool}
struct Report{lo:u64,hi:u64,used:u64}
struct Step{next:State,report:Report,status:u8,stop:bool}
#[verified] #[total] fn stream_init()->State ensures{result.count==0}{return new State{count:0,tag:-128,small:-32768,medium:-2147483648,wide:-9223372036854775808,mark:65535,top:18446744073709551615,flag:true};}
#[verified] #[total] fn stream_step(s:State,lo:u64,hi:u64,used:u64,kind:u8)->Step requires{s.count<=32} requires{used<=16&&kind<=4} ensures{result.next.count<=32}{
    let mut count:u8=s.count;if count<32{count=count+1;}
    let mut next=s; next.count=count;next.flag=!s.flag;
    return new Step{next,report:new Report{lo,hi,used},status:255,stop:kind==0&&used==1&&lo==88};
}
"#;
    #[test]
    fn exact_original_repeated_watch_unavailable_refuses_before_link() {
        let units = vec![RawModuleUnit {
            path: vec![],
            offset: 0,
            file: rable_syntax::parse_project_module(SOURCE).unwrap(),
        }];
        let proof =
            verify_pure_stream_transition(&pure_stream_transition::lower_project(units).unwrap())
                .unwrap();
        assert!(prepare(&proof).is_err());
    }
    #[test]
    fn exact_fixed_startup_direct_relocation_arithmetic_rejects_mutations() {
        let start = Range::new(0x401000, 17).unwrap();
        let main = Range::new(0x401100, 32).unwrap();
        let mut b = STARTUP.to_vec();
        let delta = i32::try_from(main.start as i64 - (start.start + 5) as i64).unwrap();
        b[1..5].copy_from_slice(&delta.to_le_bytes());
        assert!(bind_start(&b, start, main).is_ok());
        let mut corrupt = b.clone();
        corrupt[1] ^= 1;
        assert!(bind_start(&corrupt, start, main).is_err());
        let mut corrupt = b.clone();
        corrupt[8] ^= 1;
        assert!(bind_start(&corrupt, start, main).is_err());
        assert!(bind_start(&b[..16], start, main).is_err());
    }
    #[test]
    fn same_held_private_scratch_file_mode_and_bytes_fail_closed() {
        // Ordinary non-executable scratch text only; not a linked ELF.
        let dir = tempfile::tempdir().unwrap();
        let p = dir.path().join("model-only-own-stream13");
        fs::write(&p, b"private scratch bytes").unwrap();
        let held = HeldImage::hold(dir, &p).unwrap();
        held.check().unwrap();
        assert_eq!(held.bytes, b"private scratch bytes");
        held.file
            .set_permissions(fs::Permissions::from_mode(0o600))
            .unwrap();
        assert!(held.check().is_err());
        fs::write(&p, b"changed scratch bytes").unwrap();
        held.file
            .set_permissions(fs::Permissions::from_mode(0o400))
            .unwrap();
        assert!(held.check().is_err());
    }
}
