//! Isolated metadata-only inventory of one exact original benign Prefix
//! proof, its actual own caller, exact compiler-owned buffer runtime,
//! CheckedCompanion and their same private linked image. No corpus execution,
//! generated process, external object/input path, or correspondence authority.
use super::Candidate;
use object_reader::{
    Architecture, Object, ObjectKind, ObjectSection, ObjectSymbol, RelocationTarget, SectionFlags,
    SymbolKind, read::elf::ElfFile64,
};
use std::{
    collections::BTreeMap,
    fs::{self, File},
    os::unix::fs::{FileExt, MetadataExt},
};

// ELF64 little-endian program header fields. Read the actual table, including
// non-LOAD headers (e.g. GNU_STACK), not only the load iterator.
fn integer(bytes: &[u8], at: usize, n: usize) -> u64 {
    let mut field = [0; 8];
    field[..n].copy_from_slice(bytes.get(at..at + n).expect("ELF field outside image"));
    u64::from_le_bytes(field)
}
fn linked_headers(bytes: &[u8], elf: &ElfFile64<'_, object_reader::Endianness>) {
    assert_eq!(&bytes[..6], b"\x7fELF\x02\x01");
    let at = usize::try_from(integer(bytes, 32, 8)).unwrap();
    let entry_size = usize::try_from(integer(bytes, 54, 2)).unwrap();
    let count = usize::try_from(integer(bytes, 56, 2)).unwrap();
    assert_eq!(entry_size, 56);
    assert!((1..=64).contains(&count));
    let table = bytes.get(at..at + count * entry_size).unwrap();
    println!(
        "LINKED-HEADER entry={:#x} phoff={at:#x} phentsize={entry_size} phnum={count} raw={:02x?}",
        elf.entry(),
        &bytes[..64]
    );
    for (i, header) in table.chunks_exact(entry_size).enumerate() {
        let kind = integer(header, 0, 4);
        let flags = integer(header, 4, 4);
        let offset = integer(header, 8, 8);
        let address = integer(header, 16, 8);
        let physical = integer(header, 24, 8);
        let filesz = integer(header, 32, 8);
        let memsz = integer(header, 40, 8);
        let align = integer(header, 48, 8);
        println!(
            "PHDR index={i} type={kind:#x} flags={flags:#x} R={} W={} X={} offset={offset:#x} vaddr={address:#x} paddr={physical:#x} filesz={filesz:#x} memsz={memsz:#x} align={align:#x}",
            flags & 4 != 0,
            flags & 2 != 0,
            flags & 1 != 0
        );
        if kind != 1 {
            continue;
        }
        let v_end = address.checked_add(memsz).unwrap();
        let f_end = offset.checked_add(filesz).unwrap();
        assert!(f_end <= bytes.len() as u64);
        for section in elf.sections() {
            let SectionFlags::Elf { sh_flags } = section.flags() else {
                panic!("expected ELF section flags")
            };
            if sh_flags & 2 == 0 {
                continue;
            } // SHF_ALLOC
            let start = section.address();
            let end = start.checked_add(section.size()).unwrap();
            let virtual_inside = start >= address && end <= v_end;
            let file_inside = section
                .file_range()
                .map(|(off, size)| off >= offset && off.checked_add(size).unwrap() <= f_end);
            let offset_correspondence = section
                .file_range()
                .and_then(|(off, _)| Some(off.checked_sub(offset)? == start.checked_sub(address)?));
            println!(
                "LOAD-SECTION index={i} section={:?} name={:?} address={start:#x} end={end:#x} virtual_inside={virtual_inside} file_inside={file_inside:?} same_offset={offset_correspondence:?} section_flags={sh_flags:#x}",
                section.index(),
                section.name().unwrap()
            );
        }
        // Observe exact mapped data, padding, headers and load bytes. This
        // is an inventory of the actual linked image, not relocation proof.
        println!(
            "LOAD-BYTES index={i} offset={offset:#x} bytes={:02x?}",
            &bytes[usize::try_from(offset).unwrap()..usize::try_from(f_end).unwrap()]
        );
    }
}
fn inventory(
    role: &str,
    bytes: &[u8],
    linked: &ElfFile64<'_, object_reader::Endianness>,
    kind: ObjectKind,
) {
    let elf = ElfFile64::<object_reader::Endianness>::parse(bytes).unwrap();
    assert_eq!(elf.kind(), kind);
    assert_eq!(elf.architecture(), Architecture::X86_64);
    assert!(elf.is_little_endian());
    assert!(bytes.len() <= 16 * 1024 * 1024);
    println!(
        "OBJECT role={role} size={} kind={:?} arch={:?} entry={:#x}",
        bytes.len(),
        elf.kind(),
        elf.architecture(),
        elf.entry()
    );
    for symbol in elf.symbols() {
        println!(
            "SYM role={role} index={:?} name={:?} kind={:?} section={:?} scope={:?} value={:#x} size={} global={} weak={} flags={:?}",
            symbol.index(),
            symbol.name().unwrap(),
            symbol.kind(),
            symbol.section_index(),
            symbol.scope(),
            symbol.address(),
            symbol.size(),
            symbol.is_global(),
            symbol.is_weak(),
            symbol.flags()
        );
        if symbol.is_definition() && matches!(symbol.kind(), SymbolKind::Text | SymbolKind::Data) {
            let section = elf
                .section_by_index(symbol.section_index().unwrap())
                .unwrap();
            let body = section
                .data_range(symbol.address(), symbol.size())
                .ok()
                .flatten();
            println!(
                "SYMBOL-BODY role={role} name={:?} extent={} body={body:02x?}",
                symbol.name().unwrap(),
                symbol.size()
            );
        }
    }
    let mut total = BTreeMap::<String, usize>::new();
    for section in elf.sections() {
        let name = section.name().unwrap();
        let data = section.data().unwrap();
        println!(
            "SEC role={role} index={:?} name={name:?} kind={:?} address={:#x} size={} align={} file={:?} data_len={} flags={:?}",
            section.index(),
            section.kind(),
            section.address(),
            section.size(),
            section.align(),
            section.file_range(),
            data.len(),
            section.flags()
        );
        let SectionFlags::Elf { sh_flags } = section.flags() else {
            panic!("expected ELF sections")
        };
        if sh_flags & 2 != 0 {
            // Includes original STATE/FILES, readonly switch tables and
            // string payload, unwind and file-backed padding. NOBITS has
            // size but no actual backing data; do not fabricate bytes.
            println!("ALLOC-SECTION-BODY role={role} section={name:?} bytes={data:02x?}");
        }
        for (off, relocation) in section.relocations() {
            let target = match relocation.target() {
                RelocationTarget::Symbol(id) => {
                    let s = elf.symbol_by_index(id).unwrap();
                    format!(
                        "symbol:{id:?}:{:?}:section={:?}:value={:#x}:size={}",
                        s.name().unwrap(),
                        s.section_index(),
                        s.address(),
                        s.size()
                    )
                }
                RelocationTarget::Section(id) => {
                    let s = elf.section_by_index(id).unwrap();
                    format!(
                        "section:{id:?}:{:?}:value={:#x}:size={}",
                        s.name().unwrap(),
                        s.address(),
                        s.size()
                    )
                }
                other => format!("other:{other:?}"),
            };
            let flags = format!("{:?}", relocation.flags());
            *total.entry(flags.clone()).or_default() += 1;
            let position = usize::try_from(off).unwrap();
            let lo = position.saturating_sub(8);
            let hi = position.saturating_add(12).min(data.len());
            let context = data.get(lo..hi).unwrap_or_default();
            let address = section.address().checked_add(off).unwrap();
            // An exact raw observation when a unique original named code/data
            // symbol covers this site and a unique named linked symbol exists.
            // Section/table/unwind origins without such a symbol remain
            // explicitly unmapped, not guessed by section name or placement.
            let owners = elf
                .symbols()
                .filter(|s| {
                    s.is_definition()
                        && matches!(s.kind(), SymbolKind::Text | SymbolKind::Data)
                        && s.section_index() == Some(section.index())
                        && s.address() <= address
                        && s.address()
                            .checked_add(s.size())
                            .is_some_and(|end| address < end)
                })
                .collect::<Vec<_>>();
            let mut observed = None;
            if kind == ObjectKind::Relocatable
                && let [owner] = owners.as_slice()
            {
                let mut matching = linked
                    .symbols()
                    .filter(|s| s.is_definition() && s.name() == owner.name());
                if let Some(s) = matching.next()
                    && matching.next().is_none()
                {
                    let delta = address - owner.address();
                    let width = u64::from(relocation.size()).div_ceil(8);
                    if width > 0 && delta.checked_add(width).is_some_and(|end| end <= s.size()) {
                        let sec = linked.section_by_index(s.section_index().unwrap()).unwrap();
                        let site = s.address().checked_add(delta).unwrap();
                        let field = sec.data_range(site, width).unwrap().unwrap();
                        observed = Some((owner.name().unwrap(), delta, site, field));
                    }
                }
            }
            println!(
                "RELA role={role} section={name:?} off={off:#x} kind={:?} encoding={:?} size={} addend={} implicit={} raw={flags} target={target} context@{lo:#x}={context:02x?} linked_named_site={observed:02x?}",
                relocation.kind(),
                relocation.encoding(),
                relocation.size(),
                relocation.addend(),
                relocation.has_implicit_addend()
            );
        }
    }
    println!("RELOCATION-INVENTORY role={role} {total:?}");
}

#[test]
#[ignore = "exact metadata-only own Prefix original objects and one private linked image; never launch generated code"]
fn exact_fixed_own_file_prefix_runtime_companion_linked_metadata_no_launch() {
    let a =
        include_str!("../../../rable-mir/tests/fixtures/file-prefix/acquire-prefix-draft.rb.txt");
    let b =
        include_str!("../../../rable-mir/tests/fixtures/file-prefix/composite-entry-draft.rb.txt");
    let source = rable_mir::file_prefix_composite::check_file_prefix_composite_source(
        &rable_syntax::parse(&format!("{a}\n{b}")).unwrap(),
    )
    .unwrap();
    let proof = rable_logic::file_prefix_composite::verify_file_prefix_composite(&source).unwrap();
    let abi = proof.private_abi().unwrap();
    assert_eq!(abi.limit(), 16);
    // One exact existing compiler-owned runtime object and exactly one linked
    // image, retained from Candidate construction itself, no recompile/link.
    let candidate = Candidate::new(&proof).unwrap();
    candidate.check_bytes().unwrap();
    assert_eq!(candidate.caller.selected(), candidate.helper.selected());
    println!(
        "PREFIX-SOURCE mode=001 bound={} selected={} wrapper_index={} wrapper={:?} helper_index={} helper={:?} imports={:?}",
        abi.limit(),
        candidate.helper.selected(),
        abi.wrapper_index(),
        abi.entries().wrapper.name,
        abi.helper_index(),
        abi.entries().helper.name,
        candidate.caller.imports()
    );
    let linked = ElfFile64::<object_reader::Endianness>::parse(&*candidate.bytes).unwrap();
    inventory(
        "runtime",
        &candidate.runtime,
        &linked,
        ObjectKind::Relocatable,
    );
    inventory(
        "caller",
        candidate.caller.object(),
        &linked,
        ObjectKind::Relocatable,
    );
    inventory(
        "companion",
        candidate.helper.object(),
        &linked,
        ObjectKind::Relocatable,
    );
    inventory("linked", &candidate.bytes, &linked, ObjectKind::Executable);
    linked_headers(&candidate.bytes, &linked);
    candidate.caller.recheck().unwrap();
    candidate
        .helper
        .audit_linked_image(&proof, &candidate.bytes)
        .unwrap();
    let dir = File::open(candidate.directory.path()).unwrap();
    let file = File::open(&candidate.path).unwrap();
    let dm = dir.metadata().unwrap();
    let dn = fs::symlink_metadata(candidate.directory.path()).unwrap();
    let fm = file.metadata().unwrap();
    let nm = fs::symlink_metadata(&candidate.path).unwrap();
    assert!(dm.is_dir() && dn.is_dir() && fm.is_file() && nm.is_file());
    assert_eq!((dm.dev(), dm.ino()), (dn.dev(), dn.ino()));
    assert_eq!((fm.dev(), fm.ino()), (nm.dev(), nm.ino()));
    assert_eq!((fm.dev(), fm.ino()), (candidate.device, candidate.inode));
    assert_eq!(fm.mode() & 0o7777, 0o400);
    assert_eq!(dm.mode() & 0o7777, 0o700);
    assert_eq!(fm.nlink(), 1);
    assert_eq!(fm.len(), candidate.bytes.len() as u64);
    let mut readback = vec![0; candidate.bytes.len()];
    file.read_exact_at(&mut readback, 0).unwrap();
    assert_eq!(readback, candidate.bytes);
    candidate.check_bytes().unwrap();
    println!(
        "HELD-READBACK dir_mode={:#o} file_mode={:#o} directory_identity=true file_identity=true nlink={} length={} exact_readback=true",
        dm.mode() & 0o7777,
        fm.mode() & 0o7777,
        fm.nlink(),
        fm.len()
    );
    drop(file);
    drop(dir);
    candidate.close().unwrap();
    println!(
        "PREFIX-METADATA-END exact private directory cleanup completed; no generated process; no correspondence/publication authority"
    );
}
