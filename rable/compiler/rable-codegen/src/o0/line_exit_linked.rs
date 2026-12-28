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
use cranelift_object::object::{
    Architecture, Object, ObjectKind, ObjectSection, ObjectSymbol, SectionKind, SymbolKind,
    read::elf::ElfFile64,
};
use rable_logic::LineExitProof;
use rable_mir::pure_line_io as line;
use rable_semantics::{
    Stdin, bounded_line_reference::ReadOutcome, model_linux_pure_line_stdio_elf,
};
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
        let file = ElfFile64::<cranelift_object::object::Endianness>::parse(image)
            .map_err(|why| why.to_string())?;
        if file.kind() != ObjectKind::Executable
            || file.architecture() != Architecture::X86_64
            || !file.is_little_endian()
            || file.dynamic_symbols().next().is_some()
        {
            return Err(err("actual static linked line image shape differs"));
        }
        let symbol = |name: &str| -> R<_> {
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
        };
        let (base, actual) = symbol(MAIN)?;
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
            let (target, _) = symbol(name)?;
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
fn validate(
    proof: &LineExitProof,
    caller: &Caller<'_>,
    companion: &Companion<'_>,
    image: &[u8],
) -> R<usize> {
    caller.bind(proof, companion, image)?;
    let abi = plan_line(LineProfile::Exit(proof))?;
    let source = super::line_callback_plan::prepare(Source::Exit(proof))?;
    let entry = crate::pure_byte_io::helper_entry(image)?;
    if model_linux_pure_line_stdio_elf(image, FUEL, &[]).is_ok()
        || model_linux_pure_line_stdio_elf(image, FUEL, &[Stdin::Byte(88)]).is_ok()
    {
        return Err(err("incomplete original reads fabricated terminal"));
    }
    let mut count = 0;
    for row in include_str!("../line_schedules.tsv").lines() {
        let replies = schedule(row)?;
        let expected = source.observe(&replies)?;
        let reads = replies
            .iter()
            .map(|r| match r {
                ReadOutcome::Byte(n) => Stdin::Byte(*n),
                ReadOutcome::Eof => Stdin::Eof,
                ReadOutcome::Error => Stdin::Error,
            })
            .collect::<Vec<_>>();
        let model = model_linux_pure_line_stdio_elf(image, FUEL, &reads)
            .map_err(|why| format!("own line actual model {row:?}: {why}"))?;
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
        count += 1;
    }
    if count != 1863 {
        return Err(err("original line corpus count differs"));
    }
    Ok(count)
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
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("line-model-data");
        let runtime = crate::io_link::compile_runtime().unwrap();
        crate::link_parts_with_helper(
            caller.object.bytes(),
            None,
            Some(&runtime),
            Some(companion.object()),
            &path,
        )
        .unwrap();
        let image = std::fs::read(path).unwrap();
        assert_eq!(validate(&p, &caller, &companion, &image).unwrap(), 1863);
        let f = ElfFile64::<cranelift_object::object::Endianness>::parse(&*image).unwrap();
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
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    mod fixed_smoke {
        include!("line_exit_smoke.rs");
    }
}
