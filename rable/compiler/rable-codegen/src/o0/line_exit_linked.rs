//! First own O0 fixed single-line read caller and checked scalar callback.
//! Exact original LineExit proof and ABI; unchanged trusted read runtime/start,
//! all original bounded schedules compared on actual linked ELF. No launch.
use super::{
    asm::{
        Assembler, Condition as C, FunctionId, IntegerWidth, Label, Register as G, ShiftDirection,
        Signedness,
    },
    io_abi::{LineAbi, LineProfile, SourceWord, checked_query, plan_line},
    line_callback_plan::Source,
    line_callback_scalar::Candidate as Companion,
    reloc_object::{
        CHECKED_COMPANION_IMPORT, CallSite, Definition, Flavor, Import, RelocObject, RelocText,
        STDIO_READ_IMPORT, Signature, Word, line_exit_import,
    },
};
use object_reader::{
    Architecture, Object, ObjectKind, ObjectSection, ObjectSymbol, SectionKind, SymbolKind,
    read::elf::ElfFile64,
};
use rable_logic::LineExitProof;
use rable_mir::pure_line_io as line;
use rable_semantics::{
    Stdin, bounded_line_reference::ReadOutcome, model_linux_pure_line_stdio_elf,
};
use std::{
    collections::BTreeSet,
    fs,
    os::unix::fs::{FileExt, MetadataExt, PermissionsExt},
    path::PathBuf,
};
#[cfg(any(test, feature = "own-o0-original-line-build"))]
#[path = "line_exit_held.rs"]
mod held_native;
#[cfg(feature = "own-o0-original-line-build")]
#[path = "line_exit_build.rs"]
mod original_build;
#[cfg(feature = "own-o0-original-line-build")]
pub use original_build::{OwnO0LineStdioBuildReport, build_experimental_own_line_stdio_elf};

type R<T> = Result<T, String>;
const MAIN: &str = "rable_main";
const FUEL: u64 = 5_000_000;
fn err(s: &str) -> String {
    format!("private own line exit: {s}")
}
fn asm<T>(r: Result<T, super::asm::AsmError>) -> R<T> {
    r.map_err(|why| format!("{why:?}"))
}
fn maximum(a: &mut Assembler, max: u64, trap: Label) -> R<()> {
    asm(a.mov_imm(G::Rcx, max))?;
    asm(a.cmp(G::Rax, G::Rcx))?;
    asm(a.jcc(C::Above, trap))
}
fn terminal(a: &mut Assembler, abi: &LineAbi<'_>, used: u8, kind: u8, join: Label) -> R<()> {
    asm(a.mov_imm(G::Rax, u64::from(used)))?;
    asm(a.store(asm(abi.layout.slot(2))?, G::Rax))?;
    asm(a.mov_imm(G::Rax, u64::from(kind)))?;
    asm(a.store(asm(abi.layout.slot(3))?, G::Rax))?;
    asm(a.jmp(join))
}
fn call(
    a: &mut Assembler,
    calls: &mut Vec<CallSite>,
    id: usize,
    block: usize,
    statement: usize,
) -> R<()> {
    let c = asm(a.call_local(FunctionId::new(id)))?;
    calls.push(CallSite {
        caller: 0,
        block,
        statement,
        callee: id,
        opcode_offset: c.opcode_offset,
        next_offset: c.return_offset,
        signature: line_exit_import(id)
            .ok_or_else(|| err("exact fixed import absent"))?
            .1,
    });
    Ok(())
}
/// Shared original bounded framing; same fixed scalar read import for both line modes.
pub(super) fn framed_line(
    a: &mut Assembler,
    abi: &LineAbi<'_>,
    calls: &mut Vec<CallSite>,
    trap: Label,
    join: Label,
) -> R<()> {
    let stages = (0..17).map(|_| asm(a.new_label())).collect::<R<Vec<_>>>()?;
    // Zero exact physical prefix words; no read after any terminal reply.
    asm(a.mov_imm(G::Rax, 0))?;
    for i in 0..4 {
        asm(a.store(asm(abi.layout.slot(i))?, G::Rax))?;
    }
    asm(a.jmp(stages[0]))?;
    for (i, &stage) in stages.iter().enumerate() {
        let used = u8::try_from(i).map_err(|_| err("line stage width"))?;
        asm(a.bind(stage))?;
        call(a, calls, STDIO_READ_IMPORT, i, 0)?;
        maximum(a, 257, trap)?;
        let data = asm(a.new_label())?;
        let eof = asm(a.new_label())?;
        let lf = asm(a.new_label())?;
        asm(a.mov_imm(G::Rcx, 255))?;
        asm(a.cmp(G::Rax, G::Rcx))?;
        asm(a.jcc(C::BelowEq, data))?;
        asm(a.mov_imm(G::Rcx, 256))?;
        asm(a.cmp(G::Rax, G::Rcx))?;
        asm(a.jcc(C::Eq, eof))?;
        terminal(a, abi, used, line::READ_ERROR, join)?;
        asm(a.bind(eof))?;
        terminal(
            a,
            abi,
            used,
            if i == 0 {
                line::EMPTY_EOF
            } else {
                line::PARTIAL_EOF
            },
            join,
        )?;
        asm(a.bind(data))?;
        asm(a.mov_imm(G::Rcx, 10))?;
        asm(a.cmp(G::Rax, G::Rcx))?;
        asm(a.jcc(C::Eq, lf))?;
        if i == 16 {
            terminal(a, abi, used, line::OVERLONG, join)?;
        } else {
            // Fixed vacant octet in exact disjoint zero-initialized low/high
            // word. No dynamic index/address, no implicit hardware masking.
            let shift = ((i % 8) * 8) as u64;
            if shift != 0 {
                asm(a.mov_imm(G::Rcx, shift))?;
                asm(a.shift_rax(
                    IntegerWidth::W64,
                    Signedness::Unsigned,
                    ShiftDirection::Left,
                ))?;
            }
            let lane = asm(abi.layout.slot(i / 8))?;
            asm(a.load(G::Rcx, lane))?;
            asm(a.or(G::Rax, G::Rcx))?;
            asm(a.store(lane, G::Rax))?;
            asm(a.jmp(stages[i + 1]))?;
        }
        asm(a.bind(lf))?;
        terminal(a, abi, used, line::LF, join)?;
    }
    asm(a.bind(join))?;
    Ok(())
}
#[derive(Debug, Eq, PartialEq)]
struct Projection {
    text: Vec<u8>,
    defs: Vec<Definition>,
    imports: Vec<Import>,
    calls: Vec<CallSite>,
    selected: usize,
}
impl Projection {
    fn input(&self) -> RelocText<'_> {
        RelocText {
            text: &self.text,
            definitions: &self.defs,
            imports: &self.imports,
            calls: &self.calls,
            flavor: Flavor::LineExitMain { entry_id: 0 },
        }
    }
}
fn project(proof: &LineExitProof, companion: &Companion<'_>) -> R<Projection> {
    let abi = plan_line(LineProfile::Exit(proof))?;
    if !matches!(abi.proof,LineProfile::Exit(p) if std::ptr::eq(p,proof))
        || !std::ptr::eq(abi.ordinary, proof.checked_ordinary()?)
        || abi.read_stages != 17
        || abi.write_stages != 0
        || abi.calls.len() != 2
        || abi
            .calls
            .iter()
            .any(|c| c.selected != companion.selected() || c.args.len() != 5)
    {
        return Err(err("exact original line caller/callback ABI differs"));
    }
    let mut a = Assembler::new();
    let trap = asm(a.new_label())?;
    let join = asm(a.new_label())?;
    let mut calls = vec![];
    asm(a.prologue(abi.layout))?;
    framed_line(&mut a, &abi, &mut calls, trap, join)?;
    for (i, callback) in abi.calls.iter().enumerate() {
        for (position, arg) in callback.args.iter().enumerate() {
            if arg.position != position
                || arg.formal != callback.body.params[position]
                || arg.stage != asm(abi.layout.slot(4 + position))?
                || arg.register != asm(G::sysv_argument(position))?
            {
                return Err(err("exact original line staging role differs"));
            }
            match arg.origin {
                SourceWord::LineLane(lane) if lane == position && lane < 4 => {
                    asm(a.load(G::Rax, asm(abi.layout.slot(lane))?))?
                }
                SourceWord::Literal(n) if position == 4 && n == u64::from(i == 0) => {
                    asm(a.mov_imm(G::Rax, n))?
                }
                _ => return Err(err("exact line source argument origin differs")),
            }
            asm(a.store(arg.stage, G::Rax))?;
        }
        for arg in &callback.args {
            asm(a.load(arg.register, arg.stage))?;
        }
        call(&mut a, &mut calls, CHECKED_COMPANION_IMPORT, 17, i)?;
        // Both words, no truncation. Domain inspection must be exactly1;
        // malformed query cannot reach the original value call.
        asm(a.test(G::Rax, G::Rax))?;
        asm(a.jcc(C::Ne, trap))?;
        asm(a.mov_reg(G::Rax, G::Rdx))?;
        if i == 0 {
            if callback.result_max != 1 {
                return Err(err("exact domain query range differs"));
            }
            asm(a.mov_imm(G::Rcx, 1))?;
            asm(a.cmp(G::Rax, G::Rcx))?;
            asm(a.jcc(C::Ne, trap))?;
        } else {
            if callback.result_max != 255 {
                return Err(err("exact exit value range differs"));
            }
            maximum(&mut a, 255, trap)?;
        }
    }
    asm(a.epilogue())?;
    asm(a.bind(trap))?;
    asm(a.trap())?;
    let f = asm(a.finish_relocatable(FunctionId::new(0)))?;
    let text = f.bytes().to_vec();
    if f.call_sites().len() != calls.len()
        || f.call_sites().iter().zip(&calls).any(|(a, b)| {
            a.target.index() != b.callee
                || a.opcode_offset != b.opcode_offset
                || a.return_offset != b.next_offset
        })
        || f.frame() != abi.layout
    {
        return Err(err("actual line caller frame/call inventory differs"));
    }
    let defs = vec![Definition {
        id: 0,
        start: 0,
        end: text.len(),
        signature: Signature {
            params: vec![],
            result: Word::U64,
        },
        export: true,
    }];
    let imports = [STDIO_READ_IMPORT, CHECKED_COMPANION_IMPORT]
        .into_iter()
        .map(|id| Import {
            id,
            signature: line_exit_import(id).unwrap().1,
        })
        .collect();
    Ok(Projection {
        text,
        defs,
        imports,
        calls,
        selected: companion.selected(),
    })
}
struct Caller<'p> {
    proof: &'p LineExitProof,
    projection: Projection,
    object: RelocObject,
}
impl<'p> Caller<'p> {
    fn build(proof: &'p LineExitProof, companion: &Companion<'_>) -> R<Self> {
        let projection = project(proof, companion)?;
        let object = RelocObject::new(projection.input())?;
        crate::buffer_link::validate_object(
            object.bytes(),
            &["rable_entry_scalar", "rable_io_read_byte"].into(),
            &[MAIN].into(),
        )?;
        Ok(Self {
            proof,
            projection,
            object,
        })
    }
    fn bind(&self, proof: &LineExitProof, companion: &Companion<'_>, image: &[u8]) -> R<()> {
        if !std::ptr::eq(self.proof, proof) || self.projection != project(proof, companion)? {
            return Err(err("original retained line proof/caller differs"));
        }
        self.object.check_binding(self.projection.input())?;
        companion.audit_linked_image(proof, image)?;
        let file =
            ElfFile64::<object_reader::Endianness>::parse(image).map_err(|why| why.to_string())?;
        if file.kind() != ObjectKind::Executable
            || file.architecture() != Architecture::X86_64
            || !file.is_little_endian()
            || file.dynamic_symbols().next().is_some()
        {
            return Err(err("actual static linked line image shape differs"));
        }
        let (base, actual) = symbol(&file, MAIN)?;
        let mut text = self.projection.text.clone();
        if actual.len() != text.len() {
            return Err(err("actual linked caller extent differs"));
        }
        for c in &self.projection.calls {
            let (name, sig) =
                line_exit_import(c.callee).ok_or_else(|| err("exact linked import absent"))?;
            if sig != c.signature || actual[c.opcode_offset] != 0xe8 {
                return Err(err("actual linked call shape differs"));
            }
            let (target, _) = symbol(&file, name)?;
            let next = base
                .checked_add(c.next_offset as u64)
                .ok_or_else(|| err("linked call extent overflow"))?;
            let disp = i32::try_from(i128::from(target) - i128::from(next))
                .map_err(|_| err("linked call target span"))?;
            text[c.opcode_offset + 1..c.next_offset].copy_from_slice(&disp.to_le_bytes());
        }
        if text != actual {
            return Err(err("actual linked caller byte/target differs"));
        }
        Ok(())
    }
}
fn symbol<'a>(file: &ElfFile64<'a, object_reader::Endianness>, name: &str) -> R<(u64, &'a [u8])> {
    let mut symbols = file.symbols().filter(|s| s.name() == Ok(name));
    let s = symbols
        .next()
        .ok_or_else(|| err("exact linked symbol absent"))?;
    if symbols.next().is_some()
        || !s.is_global()
        || !s.is_definition()
        || s.kind() != SymbolKind::Text
        || s.size() == 0
    {
        return Err(err("exact linked symbol ambiguous"));
    }
    let sec = file
        .section_by_index(
            s.section_index()
                .ok_or_else(|| err("exact linked symbol outside section"))?,
        )
        .map_err(|why| why.to_string())?;
    if sec.kind() != SectionKind::Text {
        return Err(err("linked fixed symbol outside text"));
    }
    Ok((
        s.address(),
        sec.data_range(s.address(), s.size())
            .map_err(|why| why.to_string())?
            .ok_or_else(|| err("exact linked symbol bytes absent"))?,
    ))
}
pub(super) fn bind_runtime(image: &[u8], runtime: &[u8]) -> R<()> {
    crate::buffer_link::validate_object(
        runtime,
        &BTreeSet::new(),
        &crate::io_link::IO_FUNCTIONS.map(|(name, _)| name).into(),
    )?;
    let object =
        ElfFile64::<object_reader::Endianness>::parse(runtime).map_err(|why| why.to_string())?;
    let linked =
        ElfFile64::<object_reader::Endianness>::parse(image).map_err(|why| why.to_string())?;
    for (name, _) in crate::io_link::IO_FUNCTIONS {
        let (base, body) = symbol(&object, name)?;
        let original = object
            .symbols()
            .find(|s| s.name() == Ok(name))
            .ok_or_else(|| err("original runtime symbol absent"))?;
        let section = object
            .section_by_index(
                original
                    .section_index()
                    .ok_or_else(|| err("runtime text section absent"))?,
            )
            .map_err(|why| why.to_string())?;
        let from = base
            .checked_sub(section.address())
            .ok_or_else(|| err("runtime symbol extent"))?;
        let end = from
            .checked_add(body.len() as u64)
            .ok_or_else(|| err("runtime symbol extent"))?;
        if section
            .relocations()
            .any(|(offset, _)| offset >= from && offset < end)
            || symbol(&linked, name)?.1 != body
        {
            return Err(err("actual linked fixed runtime text differs"));
        }
    }
    let (entry, startup) = symbol(&linked, "_start")?;
    let (main, _) = symbol(&linked, MAIN)?;
    let delta = i32::try_from(i128::from(main) - i128::from(entry) - 5)
        .map_err(|_| err("startup call span"))?;
    let mut expected = [
        0xe8, 0, 0, 0, 0, 0x48, 0x89, 0xc7, 0xb8, 0x3c, 0, 0, 0, 0x0f, 0x05, 0x0f, 0x0b,
    ];
    expected[1..5].copy_from_slice(&delta.to_le_bytes());
    if entry != linked.entry() || startup != expected {
        return Err(err("actual fixed startup bytes or entry differs"));
    }
    Ok(())
}

fn incomplete_read(image: &[u8], diagnostic: &str) -> R<()> {
    incomplete_stdio(
        image,
        diagnostic,
        "rable_io_read_byte",
        "stream read schedule exhausted (inconclusive) at 0x",
    )
}

pub(super) fn incomplete_stdio(image: &[u8], diagnostic: &str, name: &str, prefix: &str) -> R<()> {
    let Some(address) = diagnostic
        .strip_prefix(prefix)
        .and_then(|tail| tail.strip_suffix(" (Syscall)"))
    else {
        return Err(err("unexpected incomplete original line I/O diagnostic"));
    };
    let pc =
        u64::from_str_radix(address, 16).map_err(|_| err("invalid missing-response syscall PC"))?;
    incomplete_stdio_site(image, name, pc)
}

pub(super) fn incomplete_stdio_site(image: &[u8], name: &str, pc: u64) -> R<()> {
    let linked =
        ElfFile64::<object_reader::Endianness>::parse(image).map_err(|why| why.to_string())?;
    let (base, body) = symbol(&linked, name)?;
    let mut sites = body
        .windows(2)
        .enumerate()
        .filter_map(|(offset, bytes)| (bytes == [0x0f, 0x05]).then_some(offset));
    let offset = pc.checked_sub(base).and_then(|n| usize::try_from(n).ok());
    if offset.is_none() || sites.next() != offset || sites.next().is_some() {
        return Err(err(
            "missing-response syscall outside unique fixed runtime site",
        ));
    }
    Ok(())
}
pub(super) fn schedule(line: &str) -> R<Vec<ReadOutcome>> {
    let (hex, end) = line
        .split_once('\t')
        .ok_or_else(|| err("original schedule row malformed"))?;
    if hex.len() > 4096
        || !hex.len().is_multiple_of(2)
        || !hex.bytes().all(|b| b.is_ascii_hexdigit())
    {
        return Err(err("original schedule byte extent malformed"));
    }
    let mut r = (0..hex.len())
        .step_by(2)
        .map(|i| {
            u8::from_str_radix(&hex[i..i + 2], 16)
                .map(ReadOutcome::Byte)
                .map_err(|why| why.to_string())
        })
        .collect::<R<Vec<_>>>()?;
    r.push(match end {
        "eof" => ReadOutcome::Eof,
        "error" => ReadOutcome::Error,
        _ => return Err(err("original schedule terminal malformed")),
    });
    Ok(r)
}
/// Same original source/ABI relation for corpus rows and a caller-supplied
/// completed abstract schedule. No alternate ELF or scalar result is trusted.
fn compare_completed(
    image: &[u8],
    source: &super::line_callback_plan::Plan<'_>,
    abi: &LineAbi<'_>,
    replies: &[ReadOutcome],
) -> R<rable_semantics::ElfPureLineStdioObservation> {
    let entry = crate::native_helper_symbol::helper_entry(image)?;
    let expected = source.observe(replies)?;
    let reads = replies
        .iter()
        .map(|r| match r {
            ReadOutcome::Byte(n) => Stdin::Byte(*n),
            ReadOutcome::Eof => Stdin::Eof,
            ReadOutcome::Error => Stdin::Error,
        })
        .collect::<Vec<_>>();
    let model = model_linux_pure_line_stdio_elf(image, FUEL, &reads)
        .map_err(|why| format!("own line actual model: {why}"))?;
    if model.stream.reads != reads[..usize::from(expected.input.attempts)]
        || model.stream.elf.exit_arg != expected.fields[0]
        || model.stream.elf.exit as u64 != expected.fields[0]
        || model.helper_entry != entry
        || model.calls.len() != 2
    {
        return Err(err("actual original line stream/result/call count differs"));
    }
    for (i, c) in model.calls.iter().enumerate() {
        let words = [c.lo, c.hi, c.used, c.kind, c.inspect];
        let (want, value) = &expected.calls[i];
        if want.as_slice() != words || c.status != 0 || c.value != *value {
            return Err(err(
                "actual original line checked callback transport differs",
            ));
        }
        let call = &abi.calls[i];
        call.check_args(&words)?;
        if i == 0 {
            checked_query(call, c.status, c.value)?;
        } else {
            call.check_result(c.status, c.value)?;
        }
    }
    Ok(model)
}

fn validate(
    proof: &LineExitProof,
    caller: &Caller<'_>,
    companion: &Companion<'_>,
    image: &[u8],
) -> R<OwnO0LineStdioModelReport> {
    caller.bind(proof, companion, image)?;
    let abi = plan_line(LineProfile::Exit(proof))?;
    let source = super::line_callback_plan::prepare(Source::Exit(proof))?;
    for reads in [&[][..], &[Stdin::Byte(88)][..]] {
        let diagnostic = match model_linux_pure_line_stdio_elf(image, FUEL, reads) {
            Err(value) => value,
            Ok(_) => return Err(err("incomplete original reads fabricated terminal")),
        };
        incomplete_read(image, &diagnostic)?;
    }
    let mut count = 0;
    let mut work = 0u64;
    let mut exits = BTreeSet::new();
    for row in include_str!("../line_schedules.tsv").lines() {
        let replies = schedule(row)?;
        let model = compare_completed(image, &source, &abi, &replies)
            .map_err(|why| format!("original line row {row:?}: {why}"))?;
        work = work
            .checked_add(model.stream.elf.instructions)
            .ok_or_else(|| err("decoded line instruction count overflow"))?;
        exits.insert(model.stream.elf.exit);
        count += 1;
    }
    if count != 1863 {
        return Err(err("original line corpus count differs"));
    }
    Ok(OwnO0LineStdioModelReport {
        modeled_complete_cases: count,
        modeled_incomplete_cases: 2,
        modeled_callback_returns: count * 2,
        modeled_instructions: work,
        modeled_exit_codes: exits.into_iter().collect(),
    })
}

/// Finite same-linked-image evidence for the admitted scalar LineStdio shape.
/// No native process, user output path, executable capability, or fallback.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OwnO0LineStdioModelReport {
    pub modeled_complete_cases: usize,
    pub modeled_incomplete_cases: usize,
    pub modeled_callback_returns: usize,
    pub modeled_instructions: u64,
    pub modeled_exit_codes: Vec<u8>,
}
pub(super) struct HeldImage {
    directory: tempfile::TempDir,
    path: PathBuf,
    file: fs::File,
    bytes: Vec<u8>,
    device: u64,
    inode: u64,
}
fn read_held(file: &fs::File) -> R<Vec<u8>> {
    let m = file.metadata().map_err(|why| why.to_string())?;
    if !m.is_file() || m.len() == 0 || m.len() > 16 * 1024 * 1024 {
        return Err(err("private linked file extent differs"));
    }
    let mut bytes = vec![0; m.len() as usize];
    file.read_exact_at(&mut bytes, 0)
        .map_err(|why| why.to_string())?;
    let end = file.metadata().map_err(|why| why.to_string())?;
    if (end.dev(), end.ino(), end.len()) != (m.dev(), m.ino(), m.len()) {
        return Err(err("private linked inode changed during read"));
    }
    Ok(bytes)
}
impl HeldImage {
    fn new(caller: &Caller<'_>, companion: &Companion<'_>, runtime: &[u8]) -> R<Self> {
        Self::link(caller.object.bytes(), companion.object(), runtime)
    }

    pub(super) fn link(caller: &[u8], companion: &[u8], runtime: &[u8]) -> R<Self> {
        let directory = tempfile::tempdir().map_err(|why| why.to_string())?;
        let output = directory.path().join("model-only-own-line");
        crate::link_parts_with_helper(caller, None, Some(runtime), Some(companion), &output)?;
        let path = fs::canonicalize(&output).map_err(|why| why.to_string())?;
        let file = fs::File::open(&path).map_err(|why| why.to_string())?;
        file.set_permissions(fs::Permissions::from_mode(0o400))
            .map_err(|why| why.to_string())?;
        let m = file.metadata().map_err(|why| why.to_string())?;
        let bytes = read_held(&file)?;
        let held = Self {
            directory,
            path,
            file,
            bytes,
            device: m.dev(),
            inode: m.ino(),
        };
        held.check()?;
        Ok(held)
    }
    #[cfg(any(test, feature = "own-o0-line-report-model"))]
    pub(super) fn model_bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub(super) fn check(&self) -> R<()> {
        for m in [fs::symlink_metadata(&self.path), self.file.metadata()] {
            let m = m.map_err(|why| why.to_string())?;
            if !m.is_file()
                || m.dev() != self.device
                || m.ino() != self.inode
                || m.permissions().mode() & 0o7777 != 0o400
                || m.len() != self.bytes.len() as u64
            {
                return Err(err("private linked model inode/mode differs"));
            }
        }
        if self.path.parent()
            != Some(
                fs::canonicalize(self.directory.path())
                    .map_err(|why| why.to_string())?
                    .as_path(),
            )
            || fs::canonicalize(&self.path).map_err(|why| why.to_string())? != self.path
            || read_held(&self.file)? != self.bytes
        {
            return Err(err("private linked model bytes/path differs"));
        }
        Ok(())
    }

    /// Data-only final readback; both distinct proof-bound line routes must
    /// close the original private inode before returning immutable bytes.
    #[cfg(feature = "own-o0-line-model")]
    pub(super) fn finish(self) -> R<(Vec<u8>, Vec<u8>)> {
        self.check()?;
        let readback = read_held(&self.file)?;
        self.check()?;
        if readback != self.bytes {
            return Err(err("final whole image readback differs"));
        }
        let Self {
            directory,
            file,
            bytes,
            ..
        } = self;
        drop(file);
        directory
            .close()
            .map_err(|why| format!("own line private cleanup: {why}"))?;
        Ok((bytes, readback))
    }
}

#[cfg(feature = "own-o0-line-model")]
struct CheckedCandidate<'p> {
    caller: Caller<'p>,
    companion: Companion<'p>,
    runtime: Vec<u8>,
    held: HeldImage,
    report: OwnO0LineStdioModelReport,
}

#[cfg(feature = "own-o0-line-model")]
fn checked_model_candidate(
    proof: &LineExitProof,
) -> Result<CheckedCandidate<'_>, super::experimental::OwnO0Error> {
    use super::experimental::OwnO0Error;
    let companion = Companion::build(Source::Exit(proof)).map_err(OwnO0Error::RouteRejected)?;
    let caller = Caller::build(proof, &companion).map_err(OwnO0Error::RouteRejected)?;
    let runtime = crate::io_link::compile_runtime().map_err(OwnO0Error::BindingRejected)?;
    let held =
        HeldImage::new(&caller, &companion, &runtime).map_err(OwnO0Error::BindingRejected)?;
    bind_runtime(&held.bytes, &runtime).map_err(OwnO0Error::BindingRejected)?;
    let report =
        validate(proof, &caller, &companion, &held.bytes).map_err(OwnO0Error::ModelRejected)?;
    held.check().map_err(OwnO0Error::BindingRejected)?;
    Ok(CheckedCandidate {
        caller,
        companion,
        runtime,
        held,
        report,
    })
}

/// Explicit admitted proof-bound LineStdio model; never uses legacy lowering.
#[cfg(feature = "own-o0-line-model")]
pub fn validate_experimental_own_line_stdio(
    proof: &LineExitProof,
) -> Result<OwnO0LineStdioModelReport, super::experimental::OwnO0Error> {
    Ok(checked_model_candidate(proof)?.report)
}

/// Exact immutable linked image and finite model evidence from the original
/// sealed LineExit proof. No pathname, execution handle, NativeReady marker,
/// public artifact publication, or implicit fallback is provided.
#[cfg(feature = "own-o0-line-model")]
pub struct OwnO0LineStdioLinkedArtifact<'p> {
    proof: &'p LineExitProof,
    caller: Caller<'p>,
    companion: Companion<'p>,
    runtime: Box<[u8]>,
    bytes: Box<[u8]>,
    readback: Box<[u8]>,
    report: OwnO0LineStdioModelReport,
    report_seal: OwnO0LineStdioModelReport,
}
#[cfg(feature = "own-o0-line-model")]
impl std::fmt::Debug for OwnO0LineStdioLinkedArtifact<'_> {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        out.debug_struct("OwnO0LineStdioLinkedArtifact")
            .field("byte_len", &self.bytes.len())
            .field("report", &self.report)
            .finish_non_exhaustive()
    }
}
#[cfg(feature = "own-o0-line-model")]
impl OwnO0LineStdioLinkedArtifact<'_> {
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }
    pub fn report(&self) -> &OwnO0LineStdioModelReport {
        &self.report
    }
    /// Reusable completed finite read-only observation of the exact retained
    /// proof and linked image (including both checked continuation returns).
    /// Reject incomplete schedules rather than implying host EOF or success.
    /// The caller supplies abstract replies only. No path, execution or new
    /// source admission. Extra replies beyond the first terminal remain unused.
    pub fn observe_completed_line(
        &self,
        proof: &LineExitProof,
        replies: &[ReadOutcome],
    ) -> Result<rable_semantics::ElfPureLineStdioObservation, super::experimental::OwnO0Error> {
        use super::experimental::OwnO0Error;
        self.check_seal(proof)
            .map_err(OwnO0Error::BindingRejected)?;
        let check = || -> R<_> {
            if replies.len() > 2049 {
                return Err(err("line observation schedule outside replay budget"));
            }
            let source = super::line_callback_plan::prepare(Source::Exit(proof))?;
            let abi = plan_line(LineProfile::Exit(proof))?;
            compare_completed(&self.bytes, &source, &abi, replies)
        };
        check().map_err(OwnO0Error::ModelRejected)
    }

    /// Reconstruct and compare the retained original caller/helper metadata,
    /// all actual linked code/call target bytes and fixed runtime/startup.
    /// The full original independent model gate is replayed on these
    /// retained bytes; matching private copies of telemetry are insufficient.
    /// Not a new execution or proof token.
    pub fn check_binding(
        &self,
        proof: &LineExitProof,
    ) -> Result<(), super::experimental::OwnO0Error> {
        use super::experimental::OwnO0Error;
        self.check_seal(proof)
            .map_err(OwnO0Error::BindingRejected)?;
        let replayed = validate(proof, &self.caller, &self.companion, &self.bytes)
            .map_err(OwnO0Error::ModelRejected)?;
        if replayed != self.report {
            return Err(OwnO0Error::BindingRejected(err(
                "replayed original line telemetry differs",
            )));
        }
        Ok(())
    }
    fn check_seal(&self, proof: &LineExitProof) -> R<()> {
        if !std::ptr::eq(self.proof, proof)
            || self.bytes != self.readback
            || self.report != self.report_seal
            || self.report.modeled_complete_cases != 1863
            || self.report.modeled_incomplete_cases != 2
            || self.report.modeled_callback_returns != 3726
            || self.report.modeled_instructions == 0
            || self.report.modeled_exit_codes.is_empty()
        {
            return Err(err(
                "retained original proof, whole image or model report differs",
            ));
        }
        self.caller.bind(proof, &self.companion, &self.bytes)?;
        bind_runtime(&self.bytes, &self.runtime)
    }
}

/// Return the same exact linked bytes already accepted by all original
/// bounded LineStdio model rows. The compiler-owned private 0400 file is
/// independently read back and destroyed before returning this model data.
#[cfg(feature = "own-o0-line-model")]
pub fn compile_experimental_own_line_stdio_linked<'p>(
    proof: &'p LineExitProof,
) -> Result<OwnO0LineStdioLinkedArtifact<'p>, super::experimental::OwnO0Error> {
    use super::experimental::OwnO0Error;
    let CheckedCandidate {
        caller,
        companion,
        runtime,
        held,
        report,
    } = checked_model_candidate(proof)?;
    let (bytes, readback) = held.finish().map_err(OwnO0Error::BindingRejected)?;
    let artifact = OwnO0LineStdioLinkedArtifact {
        proof,
        caller,
        companion,
        runtime: runtime.into_boxed_slice(),
        bytes: bytes.into_boxed_slice(),
        readback: readback.into_boxed_slice(),
        report_seal: report.clone(),
        report,
    };
    artifact
        .check_seal(proof)
        .map_err(OwnO0Error::BindingRejected)?;
    Ok(artifact)
}
#[cfg(test)]
mod tests {
    use super::*;
    use rable_mir::RawModuleUnit;
    const SOURCE: &str = r#"#[verified] fn main()->u64 effects[Io] ensures{result<=255}{let mut lo:u64=0;let mut hi:u64=0;let mut used:u64=0;let kind:u8=io_read_line16(&mut lo,&mut hi,&mut used);return used;}"#;
    fn proof(s: &str) -> LineExitProof {
        let p = rable_mir::pure_line_io::lower_project(vec![RawModuleUnit {
            path: vec![],
            offset: 0,
            file: rable_syntax::parse_project_module(s).unwrap(),
        }])
        .unwrap();
        rable_logic::prove_line_exit(rable_logic::verify_pure_line_io(&p).unwrap()).unwrap()
    }
    fn comparison_source() -> String {
        SOURCE.replace(
            "return used;",
            "if lo==hi {return 1;} if lo<hi {return 2;} return 3;",
        )
    }
    fn checked(src: &str) -> Vec<u8> {
        let p = proof(src);
        let companion = Companion::build(Source::Exit(&p)).unwrap();
        let caller = Caller::build(&p, &companion).unwrap();
        let runtime = crate::io_link::compile_runtime().unwrap();
        let held = HeldImage::new(&caller, &companion, &runtime).unwrap();
        bind_runtime(&held.bytes, &runtime).unwrap();
        assert_eq!(
            validate(&p, &caller, &companion, &held.bytes)
                .unwrap()
                .modeled_complete_cases,
            1863
        );
        held.check().unwrap();
        let image = held.bytes.clone();
        let f = ElfFile64::<object_reader::Endianness>::parse(&*image).unwrap();
        let main = f.symbols().find(|s| s.name() == Ok(MAIN)).unwrap();
        let section = f.section_by_index(main.section_index().unwrap()).unwrap();
        let (off, _) = section.file_range().unwrap();
        let start = usize::try_from(off + main.address() - section.address()).unwrap();
        let mut bad = image.clone();
        bad[start] ^= 1;
        assert!(validate(&p, &caller, &companion, &bad).is_err());
        let mut bad = image.clone();
        bad[start + caller.projection.calls[0].opcode_offset + 1] ^= 1;
        assert!(validate(&p, &caller, &companion, &bad).is_err());
        assert!(validate(&proof(src), &caller, &companion, &image).is_err());
        image
    }
    #[test]
    fn actual_linked_own_scalar_line_exit_all_original_schedules_no_host() {
        checked(SOURCE);
        checked(&comparison_source());
    }
    #[cfg(feature = "own-o0-line-model")]
    #[test]
    fn linked_line_artifact_rechecks_exact_proof_image_and_report_binding() {
        let p = proof(SOURCE);
        let other = proof(SOURCE);
        let mut a = compile_experimental_own_line_stdio_linked(&p).unwrap();
        assert!(a.check_binding(&p).is_ok());
        assert!(a.check_binding(&other).is_err());
        a.bytes[0] ^= 1;
        assert!(a.check_binding(&p).is_err());
        a.bytes[0] ^= 1;
        a.report.modeled_instructions += 1;
        assert!(a.check_binding(&p).is_err());
        a.report.modeled_instructions -= 1;
        // Two agreeing seals are not proof of actual model work or exits.
        for r in [&mut a.report, &mut a.report_seal] {
            r.modeled_instructions += 1;
        }
        assert!(
            matches!(a.check_binding(&p), Err(super::super::experimental::OwnO0Error::BindingRejected(why)) if why.contains("replayed original line telemetry"))
        );
        for r in [&mut a.report, &mut a.report_seal] {
            r.modeled_instructions -= 1;
            r.modeled_exit_codes[0] ^= 16;
        }
        assert!(
            matches!(a.check_binding(&p), Err(super::super::experimental::OwnO0Error::BindingRejected(why)) if why.contains("replayed original line telemetry"))
        );
        for r in [&mut a.report, &mut a.report_seal] {
            r.modeled_exit_codes[0] ^= 16;
        }

        let file = ElfFile64::<object_reader::Endianness>::parse(a.bytes.as_ref()).unwrap();
        let main = file.symbols().find(|s| s.name() == Ok(MAIN)).unwrap();
        let section = file
            .section_by_index(main.section_index().unwrap())
            .unwrap();
        let (off, _) = section.file_range().unwrap();
        let start = usize::try_from(off + main.address() - section.address()).unwrap();
        let displacement = start + a.caller.projection.calls[0].opcode_offset + 1;
        // Even a jointly corrupted readback copy cannot admit a modified
        // original linked call. The independent source/relocation binder
        // must reject that same-image target substitution.
        a.bytes[displacement] ^= 1;
        a.readback[displacement] ^= 1;
        assert!(a.check_binding(&p).is_err());
    }
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    mod fixed_smoke {
        include!("line_exit_smoke.rs");
    }
}
