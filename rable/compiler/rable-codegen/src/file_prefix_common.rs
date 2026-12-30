//! Backend-neutral sealed FilePrefix admission and exact retained ELF readback.
//! Only source proof and pinned object metadata; no native lowering, runtime
//! construction, publication, execution marker or alternate producer.
use object_reader::{
    Architecture, Object, ObjectKind, ObjectSection, ObjectSymbol, RelocationKind,
    RelocationTarget, SectionKind, SymbolKind, read::elf::ElfFile64,
};
use rable_logic::file_prefix_composite::VerifiedFilePrefixComposite;
use rable_mir::file_prefix::{self, FilePrefixPlan, MAX_PREFIX_BYTES};
use std::collections::{BTreeMap, BTreeSet};
#[cfg(any(test, feature = "legacy-cranelift"))]
use std::{fs, path::Path};

pub(super) const FUEL: u64 = 5_000_000;
pub(super) const MAX_IMAGE: u64 = 16 * 1024 * 1024;

pub(super) fn check(proof: &VerifiedFilePrefixComposite) -> Result<&FilePrefixPlan, String> {
    let source = proof.source();
    source
        .recheck()
        .map_err(|why| format!("file prefix source binding: {why:?}"))?;
    let plan = proof.acquisition().plan();
    file_prefix::check(plan).map_err(|why| format!("file prefix graph differs: {why:?}"))?;
    if plan != source.acquisition().plan()
        || proof.continuation().plan() != source.continuation()
        || plan.path.as_slice() != file_prefix::FIXED_PATH.as_slice()
        || plan.limit > MAX_PREFIX_BYTES
        || proof.continuation().plan().limit() != plan.limit
        || proof.acquisition().max_read_requests() != plan.limit + 1
        || proof.cases().len() != if plan.limit == 0 { 10 } else { 16 }
    {
        return Err("unsupported exact private composed file prefix profile".into());
    }
    Ok(plan)
}

// Capture exact compiler-defined text extents, allowing only known direct
// call displacements to be relocated. No arbitrary symbol/address or
// outside object can be supplied by a fixture caller.
struct CallBinding {
    offset: usize, // displacement offset within the exact function
    target: String,
}
pub(super) struct TextBinding {
    name: String,
    global: bool,
    bytes: Vec<u8>,
    calls: Vec<CallBinding>,
}
impl TextBinding {
    #[cfg(any(test, feature = "legacy-cranelift"))]
    pub(super) fn call_count(&self, symbol: &str) -> usize {
        self.calls
            .iter()
            .filter(|call| call.target == symbol)
            .count()
    }
}

pub(super) fn capture_text(
    object: &[u8],
    names: &BTreeMap<String, bool>,
    targets: &BTreeSet<String>,
) -> Result<Vec<TextBinding>, String> {
    let elf = ElfFile64::<object_reader::Endianness>::parse(object).map_err(|e| e.to_string())?;
    let mut result = Vec::new();
    for (name, &global) in names {
        let mut symbols = elf.symbols().filter(|s| s.name() == Ok(name.as_str()));
        let f = symbols.next().ok_or("missing captured prefix symbol")?;
        if symbols.next().is_some()
            || !f.is_definition()
            || f.is_global() != global
            || f.kind() != SymbolKind::Text
            || f.size() == 0
        {
            return Err("invalid captured prefix symbol identity".into());
        }
        let section = elf
            .section_by_index(f.section_index().ok_or("prefix function missing section")?)
            .map_err(|e| e.to_string())?;
        if section.kind() != SectionKind::Text {
            return Err("prefix function not in text".into());
        }
        let bytes = section
            .data_range(f.address(), f.size())
            .map_err(|e| e.to_string())?
            .ok_or("prefix function outside object section")?
            .to_vec();
        let base = f
            .address()
            .checked_sub(section.address())
            .ok_or("prefix object symbol offset")?;
        let end = base
            .checked_add(f.size())
            .ok_or("prefix object function extent")?;
        let mut calls = Vec::new();
        for (offset, reloc) in section
            .relocations()
            .filter(|(offset, _)| *offset >= base && *offset < end)
        {
            let at = usize::try_from(offset - base).map_err(|_| "prefix relocation offset")?;
            // Direct non-PIC x86 call: E8 followed by exactly four bytes.
            // Anything else is outside this initial private fixture.
            if at == 0
                || bytes.get(at - 1) != Some(&0xe8)
                || at.checked_add(4).is_none_or(|last| last > bytes.len())
                || reloc.size() != 32
                || reloc.addend() != -4
                || !matches!(
                    reloc.kind(),
                    RelocationKind::Relative | RelocationKind::PltRelative
                )
            {
                return Err("unsupported prefix text relocation".into());
            }
            let RelocationTarget::Symbol(symbol) = reloc.target() else {
                return Err("prefix relocation target is not a symbol".into());
            };
            let target = elf
                .symbol_by_index(symbol)
                .map_err(|e| e.to_string())?
                .name()
                .map_err(|e| e.to_string())?
                .to_owned();
            if !targets.contains(&target) {
                return Err("prefix relocation outside exact call set".into());
            }
            calls.push(CallBinding { offset: at, target });
        }
        calls.sort_by_key(|call| call.offset);
        if calls.windows(2).any(|p| p[0].offset + 4 > p[1].offset) {
            return Err("overlapping prefix call displacements".into());
        }
        result.push(TextBinding {
            name: name.clone(),
            global,
            bytes,
            calls,
        });
    }
    Ok(result)
}

pub(super) fn bind_text(image: &[u8], bindings: &[TextBinding]) -> Result<(), String> {
    let elf = ElfFile64::<object_reader::Endianness>::parse(image).map_err(|e| e.to_string())?;
    if elf.kind() != ObjectKind::Executable
        || elf.architecture() != Architecture::X86_64
        || !elf.is_64()
        || !elf.is_little_endian()
        || elf.dynamic_symbols().next().is_some()
    {
        return Err("prefix image must be static x86-64 ELF64".into());
    }
    let symbol = |name: &str| {
        let mut symbols = elf.symbols().filter(|s| s.name() == Ok(name));
        let f = symbols.next().ok_or("missing linked prefix function")?;
        if symbols.next().is_some()
            || !f.is_definition()
            || f.kind() != SymbolKind::Text
            || f.address() == 0
            || f.size() == 0
        {
            return Err("invalid linked prefix function identity");
        }
        Ok(f)
    };
    for binding in bindings {
        let f = symbol(&binding.name)?;
        if f.is_global() != binding.global {
            return Err("linked prefix symbol linkage differs".into());
        }
        let section = elf
            .section_by_index(f.section_index().ok_or("linked prefix section missing")?)
            .map_err(|e| e.to_string())?;
        if section.kind() != SectionKind::Text {
            return Err("linked prefix function outside text".into());
        }
        let actual = section
            .data_range(f.address(), f.size())
            .map_err(|e| e.to_string())?
            .ok_or("linked prefix function outside section")?;
        if actual.len() != binding.bytes.len() {
            return Err("linked prefix function extent differs".into());
        }
        let mut expected = binding.bytes.clone();
        for call in &binding.calls {
            let end = call.offset + 4;
            let displacement = i32::from_le_bytes(
                actual
                    .get(call.offset..end)
                    .ok_or("linked prefix call outside text")?
                    .try_into()
                    .map_err(|_| "linked prefix displacement extent")?,
            );
            let return_ip = f
                .address()
                .checked_add(end as u64)
                .ok_or("linked prefix return address overflow")?;
            let actual_target = return_ip
                .checked_add_signed(i64::from(displacement))
                .ok_or("linked prefix call target overflow")?;
            if symbol(&call.target)?.address() != actual_target {
                return Err("linked prefix call target differs".into());
            }
            expected[call.offset..end].copy_from_slice(&actual[call.offset..end]);
        }
        if actual != expected {
            return Err("linked prefix text differs from compiler output".into());
        }
    }
    Ok(())
}

#[cfg(any(test, feature = "legacy-cranelift"))]
pub(super) fn read_image(path: &Path) -> Result<Vec<u8>, String> {
    use std::io::Read;
    if !fs::symlink_metadata(path)
        .map_err(|e| e.to_string())?
        .is_file()
    {
        return Err("prefix candidate is not a regular image".into());
    }
    let file = fs::File::open(path).map_err(|e| e.to_string())?;
    let meta = file.metadata().map_err(|e| e.to_string())?;
    if !meta.is_file() || meta.len() > MAX_IMAGE {
        return Err("prefix candidate image outside budget".into());
    }
    let mut bytes = Vec::new();
    file.take(MAX_IMAGE + 1)
        .read_to_end(&mut bytes)
        .map_err(|e| e.to_string())?;
    if bytes.len() as u64 != meta.len() || bytes.len() as u64 > MAX_IMAGE {
        return Err("prefix candidate image extent differs".into());
    }
    Ok(bytes)
}
