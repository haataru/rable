//! Static authentication for the private path compiler's same-image
//! machine catalog. It does not execute instructions, introduce syscall
//! behavior, or change any other model's instruction set.
use super::{
    Image, STACK_TOP, byte_memory, closed_stream_fixture::fixed_fixture_symbols, err, word,
};
use iced_x86::{Decoder, DecoderOptions, FlowControl, Mnemonic, OpKind};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PathImageMachineOrigin {
    Startup,
    Driver,
    Runtime,
    Ordinary,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PathImageMachineRange {
    pub name: String,
    pub start: u64,
    pub end: u64,
    pub global: bool,
    pub origin: PathImageMachineOrigin,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PathImageMachineCall {
    pub caller: String,
    pub callee: String,
    pub instruction: u64,
    pub return_to: u64,
    pub origin: PathImageMachineOrigin,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PathImageBufferStateRange {
    pub start: u64,
    pub end: u64,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PathImageMachinePlan {
    pub functions: Vec<PathImageMachineRange>,
    pub import_calls: Vec<PathImageMachineCall>,
    pub exit_pc: u64,
    pub buffer_state: PathImageBufferStateRange,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PathImageSyscallSite {
    pub function: String,
    pub pc: u64,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PathImageTailTransfer {
    pub caller: String,
    pub callee: String,
    pub instruction: u64,
}

pub struct PathImageMachineCatalog {
    plan: PathImageMachinePlan,
    direct_calls: Vec<PathImageMachineCall>,
    runtime_syscalls: Vec<PathImageSyscallSite>,
    tail_transfers: Vec<PathImageTailTransfer>,
    instruction_starts: BTreeSet<u64>,
    excluded_text_bytes: usize,
}

/// Only these actual exported runtime activations can issue the indicated
/// syscall numbers. The later CPU observer must authenticate the activation,
/// exact PC and actual argument/descriptor state; this is not a generic
/// syscall permission or a substitute for its independent ledger.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PathRuntimeEffectRole {
    BufferNew,
    BufferRelease,
    ReaderOpen,
    ReaderRead,
    ReaderClose,
    WriterCreate,
    WriterWrite,
    WriterClose,
}
impl PathRuntimeEffectRole {
    pub fn from_export(name: &str) -> Option<Self> {
        Some(match name {
            "rable_buffer_new" => Self::BufferNew,
            "rable_buffer_release" => Self::BufferRelease,
            "rable_file_open_readonly" => Self::ReaderOpen,
            "rable_file_read_into" => Self::ReaderRead,
            "rable_file_close" => Self::ReaderClose,
            "rable_file_create_new" => Self::WriterCreate,
            "rable_file_write_from" => Self::WriterWrite,
            "rable_file_writer_close" => Self::WriterClose,
            _ => return None,
        })
    }
    pub const fn allows(self, number: u64) -> bool {
        match self {
            Self::BufferNew => matches!(number, 9 | 11), // existing mmap/null cleanup
            Self::BufferRelease => number == 11,
            Self::ReaderOpen | Self::WriterCreate => matches!(number, 257 | 332 | 138 | 3),
            Self::ReaderRead => number == 0,
            Self::ReaderClose | Self::WriterClose => number == 3,
            Self::WriterWrite => number == 1,
        }
    }
}

impl PathImageMachineCatalog {
    pub fn plan(&self) -> &PathImageMachinePlan {
        &self.plan
    }
    pub fn direct_calls(&self) -> &[PathImageMachineCall] {
        &self.direct_calls
    }
    pub fn runtime_syscalls(&self) -> &[PathImageSyscallSite] {
        &self.runtime_syscalls
    }
    pub fn tail_transfers(&self) -> &[PathImageTailTransfer] {
        &self.tail_transfers
    }
    pub fn contains_instruction(&self, pc: u64) -> bool {
        self.instruction_starts.contains(&pc)
    }
    pub fn excluded_text_bytes(&self) -> usize {
        self.excluded_text_bytes
    }
    /// The caller still must independently verify the live call activation
    /// and exact kernel protocol; PC and role are necessary, not sufficient.
    pub fn runtime_site_allows(&self, pc: u64, active_export: &str, number: u64) -> bool {
        self.runtime_syscalls.iter().any(|s| s.pc == pc)
            && PathRuntimeEffectRole::from_export(active_export)
                .is_some_and(|role| role.allows(number))
    }
}
const GLOBALS: [(&str, PathImageMachineOrigin); 20] = [
    ("_start", PathImageMachineOrigin::Startup),
    ("rable_path_pair_handoff", PathImageMachineOrigin::Driver),
    ("rable_mini_path_prepare", PathImageMachineOrigin::Ordinary),
    ("rable_mini_path_word_at", PathImageMachineOrigin::Ordinary),
    ("rable_buffer_new", PathImageMachineOrigin::Runtime),
    ("rable_buffer_grow", PathImageMachineOrigin::Runtime),
    ("rable_buffer_push", PathImageMachineOrigin::Runtime),
    ("rable_buffer_read", PathImageMachineOrigin::Runtime),
    ("rable_buffer_write", PathImageMachineOrigin::Runtime),
    ("rable_buffer_len", PathImageMachineOrigin::Runtime),
    ("rable_buffer_cap", PathImageMachineOrigin::Runtime),
    ("rable_buffer_release", PathImageMachineOrigin::Runtime),
    ("rable_file_path_valid", PathImageMachineOrigin::Runtime),
    ("rable_path_pair_validate", PathImageMachineOrigin::Runtime),
    ("rable_file_open_readonly", PathImageMachineOrigin::Runtime),
    ("rable_file_read_into", PathImageMachineOrigin::Runtime),
    ("rable_file_close", PathImageMachineOrigin::Runtime),
    ("rable_file_create_new", PathImageMachineOrigin::Runtime),
    ("rable_file_write_from", PathImageMachineOrigin::Runtime),
    ("rable_file_writer_close", PathImageMachineOrigin::Runtime),
];
const DRIVER_IMPORTS: [&str; 15] = [
    "rable_buffer_new",
    "rable_buffer_push",
    "rable_buffer_read",
    "rable_buffer_len",
    "rable_buffer_release",
    "rable_file_path_valid",
    "rable_path_pair_validate",
    "rable_file_open_readonly",
    "rable_file_read_into",
    "rable_file_close",
    "rable_file_create_new",
    "rable_file_write_from",
    "rable_file_writer_close",
    "rable_mini_path_prepare",
    "rable_mini_path_word_at",
];

// Authenticate the exact opt-in state marker independently of the link
// metadata, including actual initial bytes and their writable LOAD mapping.
fn state_range(bytes: &[u8]) -> Result<PathImageBufferStateRange, String> {
    let shoff = usize::try_from(word(bytes, 40, 8)?).map_err(|_| "path state section offset")?;
    let count = word(bytes, 60, 2)? as usize;
    if word(bytes, 58, 2)? != 64 || count == 0 || count > 1024 {
        return err("path state section table budget");
    }
    let end = shoff
        .checked_add(count * 64)
        .ok_or("path state section overflow")?;
    let table = bytes
        .get(shoff..end)
        .ok_or("truncated path state section table")?;
    let section = |i: usize| -> Result<&[u8], String> {
        if i >= count {
            return err("path state section missing");
        }
        Ok(&table[i * 64..(i + 1) * 64])
    };
    let section_bytes = |h: &[u8]| -> Result<&[u8], String> {
        let start = usize::try_from(word(h, 24, 8)?).map_err(|_| "path state file offset")?;
        let size = usize::try_from(word(h, 32, 8)?).map_err(|_| "path state size")?;
        bytes
            .get(start..start.checked_add(size).ok_or("path state file overflow")?)
            .ok_or_else(|| "truncated path state file data".to_string())
    };
    let mut symtab = None;
    for h in table.as_chunks::<64>().0 {
        if word(h, 4, 4)? == 2 && symtab.replace(h).is_some() {
            return err("duplicate path state symbol table");
        }
    }
    let symtab = symtab.ok_or("path state symbol table absent")?;
    if word(symtab, 56, 8)? != 24 {
        return err("path state symbol width");
    }
    let strings = section(word(symtab, 40, 4)? as usize)?;
    if word(strings, 4, 4)? != 3 {
        return err("path state strings invalid");
    }
    let strings = section_bytes(strings)?;
    let symbols = section_bytes(symtab)?;
    if !symbols.len().is_multiple_of(24) || symbols.len() / 24 > 65536 {
        return err("path state symbol budget");
    }
    let mut found = None;
    for sym in symbols.as_chunks::<24>().0 {
        let name = word(sym, 0, 4)? as usize;
        if !strings
            .get(name..)
            .is_some_and(|s| s.starts_with(b"rable_path_buffer_state\0"))
        {
            continue;
        }
        let h = section(word(sym, 6, 2)? as usize)?;
        let start = word(sym, 8, 8)?;
        let size = word(sym, 16, 8)?;
        let offset = usize::try_from(
            start
                .checked_sub(word(h, 16, 8)?)
                .ok_or("path state symbol offset")?,
        )
        .map_err(|_| "path state symbol offset")?;
        if sym[4] != 0x11
            || sym[5] != 0
            || size != 520
            || !start.is_multiple_of(8)
            || word(h, 4, 4)? != 1
            || word(h, 8, 8)? & 7 != 3
            || word(h, 48, 8)? < 8
        {
            return err("path state symbol type/layout differs");
        }
        let data = section_bytes(h)?
            .get(offset..offset.checked_add(520).ok_or("path state extent")?)
            .ok_or("state outside data section")?;
        if data[..512].iter().any(|b| *b != 0) || data[512..] != 1u64.to_le_bytes() {
            return err("path state initial bytes differ");
        }
        let end = start.checked_add(520).ok_or("path state extent")?;
        if found
            .replace((PathImageBufferStateRange { start, end }, data))
            .is_some()
        {
            return err("duplicate path state symbol");
        }
    }
    let (state, data) = found.ok_or("missing exact path buffer state")?;
    let off = usize::try_from(word(bytes, 32, 8)?).map_err(|_| "path state LOAD offset")?;
    let count = word(bytes, 56, 2)? as usize;
    if count == 0 || count > 256 || word(bytes, 54, 2)? != 56 {
        return err("path state LOAD budget");
    }
    let phdr = bytes
        .get(
            off..off
                .checked_add(count * 56)
                .ok_or("path state LOAD overflow")?,
        )
        .ok_or("path state LOAD truncated")?;
    let mut mapped = false;
    for h in phdr.as_chunks::<56>().0 {
        if word(h, 0, 4)? != 1 || word(h, 4, 4)? != 6 {
            continue;
        }
        let base = word(h, 16, 8)?;
        if state.start < base
            || state.end
                > base
                    .checked_add(word(h, 32, 8)?)
                    .ok_or("path state LOAD extent")?
        {
            continue;
        }
        let at = usize::try_from(
            word(h, 8, 8)?
                .checked_add(state.start - base)
                .ok_or("path state LOAD file offset")?,
        )
        .map_err(|_| "path state LOAD file offset")?;
        if mapped
            || bytes.get(at..at.checked_add(520).ok_or("state mapping file extent")?) != Some(data)
        {
            return err("path state linked mapping differs");
        }
        mapped = true;
    }
    if !mapped {
        return err("path state not in exact writable file-backed LOAD");
    }
    Ok(state)
}

/// Authenticate exact actual linked symbols and instruction boundaries.
/// No host filesystem, descriptors, path lookup or syscall execution.
/// Reject indirect control transfers and cross-origin tail calls rather
/// than silently widening a legacy model. Internal direct branches and
/// calls are retained for the separate runtime observer.
#[doc(hidden)]
pub fn authenticate_path_image_machine_catalog(
    bytes: &[u8],
    plan: &PathImageMachinePlan,
) -> Result<PathImageMachineCatalog, String> {
    if bytes.len() > 16 * 1024 * 1024
        || plan.functions.len() > 1024
        || plan.import_calls.len() > 4096
    {
        return err("private path machine catalog budget exceeded");
    }
    let mut static_memory = byte_memory::Memory::new(0)?;
    let image = Image::new(bytes, Some(&mut static_memory))?;
    if state_range(bytes)? != plan.buffer_state {
        return err("path buffer state range identity differs");
    }
    let mut initial = [0u8; 520];
    if !static_memory.read(plan.buffer_state.start, &mut initial)
        || initial[..512].iter().any(|b| *b != 0)
        || initial[512..] != 1u64.to_le_bytes()
    {
        return err("actual mapped path buffer state differs");
    }
    let mut by_start = BTreeMap::new();
    let mut names = BTreeSet::new();
    let mut ranges = plan.functions.iter().collect::<Vec<_>>();
    ranges.sort_by_key(|r| r.start);
    let mut total = 0u64;
    let mut global = BTreeSet::new();
    for (i, r) in ranges.iter().enumerate() {
        if r.name.is_empty()
            || r.name.len() > 1024
            || r.name.as_bytes().contains(&0)
            || r.start >= r.end
            || r.end >= STACK_TOP
            || i > 0 && ranges[i - 1].end > r.start
            || !names.insert(r.name.as_str())
            || by_start.insert(r.start, *r).is_some()
        {
            return err("invalid/overlapping private path range");
        }
        total = total
            .checked_add(r.end - r.start)
            .ok_or("path range extent overflow")?;
        if total > 8 * 1024 * 1024 {
            return err("path code byte budget exceeded");
        }
        let mut name = r.name.as_bytes().to_vec();
        name.push(0);
        let [actual] =
            fixed_fixture_symbols(bytes, [(&name[..], if r.global { 0x12 } else { 2 })])?;
        if actual != (r.start, r.end) {
            return err("actual private path symbol range differs");
        }
        if r.global {
            if !GLOBALS.contains(&(r.name.as_str(), r.origin)) || !global.insert(r.name.as_str()) {
                return err("unexpected path global symbol role");
            }
        } else if r.origin == PathImageMachineOrigin::Startup && r.name != "rable_path_pair_scan" {
            return err("unexpected startup local symbol");
        } else if r.origin == PathImageMachineOrigin::Ordinary && !r.name.starts_with("rable_fn_") {
            return err("unexpected ordinary local symbol");
        }
    }
    if global.len() != GLOBALS.len()
        || !names.contains("rable_path_pair_scan")
        || by_start
            .get(&image.entry)
            .is_none_or(|r| r.name != "_start")
    {
        return err("private path global/entry inventory differs");
    }
    let mut direct_calls = vec![];
    let mut imports = vec![];
    let mut runtime_syscalls = vec![];
    let mut tail_transfers = vec![];
    let mut exit_count = 0;
    let mut instruction_starts = BTreeSet::new();
    let mut excluded_text_bytes = 0;
    for r in ranges {
        let text = image
            .code
            .iter()
            .find_map(|s| {
                let lo = usize::try_from(r.start.checked_sub(s.addr)?).ok()?;
                let hi = usize::try_from(r.end.checked_sub(s.addr)?).ok()?;
                s.data.get(lo..hi)
            })
            .ok_or("path function outside actual executable bytes")?;
        // Cranelift may keep inline constant-pool bytes at the end of
        // text symbols. Decode the complete statically reachable CFG
        // instead of pretending all bytes are instructions. Runtime
        // dispatch must subsequently use only these authenticated starts.
        let mut work = vec![r.start];
        let mut occupied = vec![false; text.len()];
        while let Some(pc) = work.pop() {
            if pc < r.start || pc >= r.end {
                return err("reachable path control falls outside function");
            }
            if instruction_starts.contains(&pc) {
                continue;
            }
            let offset = usize::try_from(pc - r.start).map_err(|_| "path instruction offset")?;
            let mut decoder = Decoder::with_ip(64, &text[offset..], pc, DecoderOptions::NONE);
            let i = decoder.decode();
            if i.is_invalid() || i.next_ip() > r.end {
                return Err(format!(
                    "invalid reachable path instruction {} at {:#x}",
                    r.name, pc
                ));
            }
            let used = &mut occupied[offset..offset + i.len()];
            if used.iter().any(|b| *b) {
                return err("overlapping reachable path instruction decode");
            }
            used.fill(true);
            instruction_starts.insert(pc);
            if i.mnemonic() == Mnemonic::Syscall {
                match r.origin {
                    PathImageMachineOrigin::Startup
                        if r.name == "_start" && i.ip() == plan.exit_pc =>
                    {
                        exit_count += 1
                    }
                    PathImageMachineOrigin::Runtime => {
                        runtime_syscalls.push(PathImageSyscallSite {
                            function: r.name.clone(),
                            pc: i.ip(),
                        });
                        work.push(i.next_ip());
                    }
                    _ => return err("syscall outside exact startup/runtime catalog"),
                }
                continue;
            }
            match i.flow_control() {
                FlowControl::Call => {
                    if i.op0_kind() != OpKind::NearBranch64 {
                        return err("private path call is not direct");
                    }
                    let target = by_start
                        .get(&i.near_branch_target())
                        .ok_or("path call target is not exact function entry")?;
                    let call = PathImageMachineCall {
                        caller: r.name.clone(),
                        callee: target.name.clone(),
                        instruction: i.ip(),
                        return_to: i.next_ip(),
                        origin: r.origin,
                    };
                    if target.origin != r.origin {
                        if !(r.origin == PathImageMachineOrigin::Startup
                            && r.name == "_start"
                            && target.name == "rable_path_pair_handoff"
                            || r.origin == PathImageMachineOrigin::Driver
                                && DRIVER_IMPORTS.contains(&target.name.as_str()))
                        {
                            return err("unexpected cross-origin path call");
                        }
                        imports.push(call.clone());
                    }
                    direct_calls.push(call);
                    work.push(i.next_ip());
                }
                FlowControl::IndirectCall | FlowControl::IndirectBranch => {
                    return err("private path indirect control transfer is unsupported");
                }
                FlowControl::UnconditionalBranch | FlowControl::ConditionalBranch => {
                    if i.op0_kind() != OpKind::NearBranch64 {
                        return err("private path non-near branch unsupported");
                    }
                    let target = i.near_branch_target();
                    if i.flow_control() == FlowControl::ConditionalBranch {
                        work.push(i.next_ip());
                    }
                    if target < r.start || target >= r.end {
                        let dest = by_start
                            .get(&target)
                            .ok_or("path branch outside exact functions")?;
                        if i.flow_control() != FlowControl::UnconditionalBranch
                            || dest.origin != r.origin
                        {
                            return err(
                                "private path cross-role conditional/tail transfer refused",
                            );
                        }
                        tail_transfers.push(PathImageTailTransfer {
                            caller: r.name.clone(),
                            callee: dest.name.clone(),
                            instruction: i.ip(),
                        });
                    } else {
                        work.push(target);
                    }
                }
                FlowControl::Next => work.push(i.next_ip()),
                FlowControl::Return | FlowControl::Exception => {}
                _ => return err("unadmitted reachable path control-flow category"),
            }
        }
        excluded_text_bytes += occupied.iter().filter(|b| !**b).count();
    }
    imports.sort_by_key(|c| c.instruction);
    let mut expected = plan.import_calls.clone();
    expected.sort_by_key(|c| c.instruction);
    let driver: BTreeSet<_> = imports
        .iter()
        .filter(|c| c.origin == PathImageMachineOrigin::Driver)
        .map(|c| c.callee.as_str())
        .collect();
    if exit_count != 1
        || imports != expected
        || driver != DRIVER_IMPORTS.into()
        || imports
            .iter()
            .filter(|c| c.origin == PathImageMachineOrigin::Startup)
            .count()
            != 1
    {
        return err("actual path call/exit inventory differs");
    }
    Ok(PathImageMachineCatalog {
        plan: plan.clone(),
        direct_calls,
        runtime_syscalls,
        tail_transfers,
        instruction_starts,
        excluded_text_bytes,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn path_syscall_roles_do_not_authorize_unrelated_operations() {
        assert_eq!(
            PathRuntimeEffectRole::from_export("rable_buffer_grow"),
            None
        );
        assert_eq!(
            PathRuntimeEffectRole::from_export("rable_path_pair_validate"),
            None
        );
        assert!(PathRuntimeEffectRole::WriterCreate.allows(257));
        assert!(!PathRuntimeEffectRole::WriterCreate.allows(1));
        assert!(PathRuntimeEffectRole::WriterWrite.allows(1));
        assert!(!PathRuntimeEffectRole::WriterWrite.allows(0));
        assert!(PathRuntimeEffectRole::ReaderRead.allows(0));
        assert!(!PathRuntimeEffectRole::ReaderOpen.allows(1));
        assert!(PathRuntimeEffectRole::BufferNew.allows(9));
        assert!(!PathRuntimeEffectRole::BufferRelease.allows(9));
    }
}
