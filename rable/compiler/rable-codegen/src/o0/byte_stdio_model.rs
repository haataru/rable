//! First own O0 byte-effect caller and checked companion. Fixed existing
//! startup and runtime linkage only after original proof-bound generation.
//! No process execution or public route. Model uses the actual linked ELF.
use super::{
    asm::{AsmError, Assembler, Condition as C, FunctionId, Label, Register as G},
    byte_stdio_companion::Candidate as Companion,
    byte_stdio_lower::{ByteStdioPlan, EffectSite, Site, plan_byte_stdio},
    reloc_object::{
        CHECKED_COMPANION_IMPORT, CallSite, Definition, Flavor, Import, RelocObject, RelocText,
        STDIO_READ_IMPORT, STDIO_WRITE_IMPORT, Signature, Word, byte_stdio_import,
    },
};
use object_reader::{
    Architecture, Object, ObjectKind, ObjectSection, ObjectSymbol, SectionKind, SymbolKind,
    read::elf::ElfFile64,
};
use rable_logic::{
    ProofNormalObservation, ProofReadOutcome, ProofValue, ProofWriteObservation, VerifiedPureByteIo,
};
use rable_mir::{
    byte_buffer::{Exit, Operand},
    pure_byte_io::Op,
};
use rable_semantics::{Stdin, Stdout};
use std::collections::{BTreeMap, BTreeSet};

const MAIN: &str = "rable_main";
const ENTRY: usize = 0;
const FUEL: u64 = 5_000_000;
type R<T> = Result<T, String>;
fn err(why: &str) -> String {
    format!("private own byte stdio: {why}")
}
fn asm<T>(r: Result<T, AsmError>) -> R<T> {
    r.map_err(|why| format!("{why:?}"))
}
fn import_id(site: EffectSite) -> (Site, usize) {
    match site {
        EffectSite::Read { site, .. } => (site, STDIO_READ_IMPORT),
        EffectSite::Callback { site, .. } => (site, CHECKED_COMPANION_IMPORT),
        EffectSite::Write { site, .. } => (site, STDIO_WRITE_IMPORT),
    }
}
fn operand(a: &mut Assembler, p: &ByteStdioPlan<'_>, v: Operand, reg: G) -> R<()> {
    asm(match v {
        Operand::Local(id) => a.load(reg, p.role(id)?),
        Operand::U8(v) => a.mov_imm(reg, u64::from(v)),
        Operand::U64(v) => a.mov_imm(reg, v),
        Operand::Bool(v) => a.mov_imm(reg, u64::from(v)),
    })
}
fn require_max(a: &mut Assembler, max: u64, trap: Label) -> R<()> {
    asm(a.mov_imm(G::Rcx, max))?;
    asm(a.cmp(G::Rax, G::Rcx))?;
    asm(a.jcc(C::Above, trap))
}
#[derive(Debug, Eq, PartialEq)]
struct Projection {
    text: Vec<u8>,
    definitions: Vec<Definition>,
    imports: Vec<Import>,
    calls: Vec<CallSite>,
    effects: Vec<EffectSite>,
}
impl Projection {
    fn input(&self) -> RelocText<'_> {
        RelocText {
            text: &self.text,
            definitions: &self.definitions,
            imports: &self.imports,
            calls: &self.calls,
            flavor: Flavor::ByteStdioMain { entry_id: ENTRY },
        }
    }
}
fn project(proof: &VerifiedPureByteIo, companion: &Companion<'_>) -> R<Projection> {
    let p = plan_byte_stdio(proof)?;
    companion.check(proof)?;
    if companion.selected() != p.callback().selected() || !p.effects().contains(&companion.site()) {
        return Err(err("exact selected companion differs"));
    }
    let mut a = Assembler::new();
    let mut labels = BTreeMap::new();
    for &b in p.order() {
        labels.insert(b, asm(a.new_label())?);
    }
    let trap = asm(a.new_label())?;
    asm(a.prologue(p.layout()))?;
    let mut effects = vec![];
    let mut calls = vec![];
    for &block in p.order() {
        asm(a.bind(labels[&block]))?;
        let b = &p.body().blocks()[block];
        for (operation, op) in b.ops.iter().enumerate() {
            let site = Site { block, operation };
            if let Some(effect) = p
                .effects()
                .iter()
                .find(|e| import_id(**e).0 == site)
                .copied()
            {
                let (_, id) = import_id(effect);
                let (name, sig) =
                    byte_stdio_import(id).ok_or_else(|| err("fixed import absent"))?;
                if name != effect.signature().0 || sig.params.len() != effect.signature().1 {
                    return Err(err("fixed effect ABI differs"));
                }
                match effect {
                    EffectSite::Callback { input, .. } => {
                        asm(a.load(G::Rax, p.role(input)?))?;
                        require_max(&mut a, 255, trap)?;
                        asm(a.mov_reg(G::Rdi, G::Rax))?;
                    }
                    EffectSite::Write { byte, .. } => {
                        asm(a.load(G::Rax, p.role(byte)?))?;
                        require_max(&mut a, 255, trap)?;
                        asm(a.mov_reg(G::Rdi, G::Rax))?;
                    }
                    EffectSite::Read { .. } => {}
                }
                let c = asm(a.call_local(FunctionId::new(id)))?;
                calls.push(CallSite {
                    caller: ENTRY,
                    block,
                    statement: operation,
                    callee: id,
                    opcode_offset: c.opcode_offset,
                    next_offset: c.return_offset,
                    signature: sig,
                });
                effects.push(effect);
                match (effect, op.clone()) {
                    (EffectSite::Read { byte, status, .. }, Op::Read { byte: b, status: s })
                        if (byte, status) == (b, s) =>
                    {
                        require_max(&mut a, 257, trap)?;
                        let data = asm(a.new_label())?;
                        let done = asm(a.new_label())?;
                        asm(a.mov_imm(G::Rcx, 255))?;
                        asm(a.cmp(G::Rax, G::Rcx))?;
                        asm(a.jcc(C::BelowEq, data))?;
                        // Nondata 256 -> EOF 1; 257 -> error 2. Initialize byte to zero.
                        asm(a.sub(G::Rax, G::Rcx))?;
                        asm(a.store(p.role(status)?, G::Rax))?;
                        asm(a.mov_imm(G::Rax, 0))?;
                        asm(a.store(p.role(byte)?, G::Rax))?;
                        asm(a.jmp(done))?;
                        asm(a.bind(data))?;
                        asm(a.store(p.role(byte)?, G::Rax))?;
                        asm(a.mov_imm(G::Rax, 0))?;
                        asm(a.store(p.role(status)?, G::Rax))?;
                        asm(a.bind(done))?;
                    }
                    (
                        EffectSite::Callback {
                            dest,
                            input,
                            helper,
                            ..
                        },
                        Op::Call {
                            dest: d,
                            input: i,
                            helper: h,
                        },
                    ) if (dest, input, helper) == (d, i, h) && effect == companion.site() => {
                        // RAX checked status must be exactly zero, RDX full byte.
                        asm(a.test(G::Rax, G::Rax))?;
                        asm(a.jcc(C::Ne, trap))?;
                        asm(a.mov_reg(G::Rax, G::Rdx))?;
                        require_max(&mut a, 255, trap)?;
                        asm(a.store(p.role(dest)?, G::Rax))?;
                    }
                    (
                        EffectSite::Write { byte, success, .. },
                        Op::Write {
                            byte: b,
                            success: s,
                        },
                    ) if (byte, success) == (b, s) => {
                        let ok = asm(a.new_label())?;
                        let done = asm(a.new_label())?;
                        asm(a.test(G::Rax, G::Rax))?;
                        asm(a.jcc(C::Eq, ok))?;
                        asm(a.mov_imm(G::Rcx, u64::MAX))?;
                        asm(a.cmp(G::Rax, G::Rcx))?;
                        asm(a.jcc(C::Ne, trap))?;
                        asm(a.mov_imm(G::Rax, 0))?;
                        asm(a.jmp(done))?;
                        asm(a.bind(ok))?;
                        asm(a.mov_imm(G::Rax, 1))?;
                        asm(a.bind(done))?;
                        asm(a.store(p.role(success)?, G::Rax))?;
                    }
                    _ => return Err(err("effect source packet differs")),
                }
            } else {
                match *op {
                    Op::Assign { dest, value } => {
                        operand(&mut a, &p, value, G::Rax)?;
                        asm(a.store(p.role(dest)?, G::Rax))?;
                    }
                    Op::Eq { dest, left, right } => {
                        operand(&mut a, &p, left, G::Rax)?;
                        operand(&mut a, &p, right, G::Rcx)?;
                        asm(a.cmp(G::Rax, G::Rcx))?;
                        asm(a.setcc(G::Rax, C::Eq))?;
                        asm(a.store(p.role(dest)?, G::Rax))?;
                    }
                    _ => return Err(err("missing exact source effect packet")),
                }
            }
        }
        match b.exit {
            Exit::Goto(next) => asm(a.jmp(labels[&next]))?,
            Exit::Branch {
                condition,
                then_block,
                else_block,
            } => {
                operand(&mut a, &p, condition, G::Rax)?;
                require_max(&mut a, 1, trap)?;
                asm(a.test(G::Rax, G::Rax))?;
                asm(a.jcc(C::Ne, labels[&then_block]))?;
                asm(a.jmp(labels[&else_block]))?;
            }
            Exit::Return(Some(value)) => {
                operand(&mut a, &p, value, G::Rax)?;
                require_max(&mut a, 3, trap)?;
                asm(a.epilogue())?;
            }
            _ => return Err(err("unsupported original exit")),
        }
    }
    asm(a.bind(trap))?;
    asm(a.trap())?;
    let f = asm(a.finish_relocatable(FunctionId::new(ENTRY)))?;
    if effects.len() != 3
        || p.effects().iter().any(|e| !effects.contains(e))
        || f.call_sites().len() != calls.len()
        || f.frame() != p.layout()
    {
        return Err(err("incomplete original effect/frame catalog"));
    }
    for (c, r) in f.call_sites().iter().zip(&calls) {
        if (c.target.index(), c.opcode_offset, c.return_offset)
            != (r.callee, r.opcode_offset, r.next_offset)
        {
            return Err(err("actual E8 capture differs"));
        }
    }
    let text = f.bytes().to_vec();
    let definitions = vec![Definition {
        id: ENTRY,
        start: 0,
        end: text.len(),
        signature: Signature {
            params: vec![],
            result: Word::U8,
        },
        export: true,
    }];
    let imports = [
        CHECKED_COMPANION_IMPORT,
        STDIO_READ_IMPORT,
        STDIO_WRITE_IMPORT,
    ]
    .into_iter()
    .map(|id| Import {
        id,
        signature: byte_stdio_import(id).unwrap().1,
    })
    .collect();
    Ok(Projection {
        text,
        definitions,
        imports,
        calls,
        effects,
    })
}
struct Caller<'p> {
    proof: &'p VerifiedPureByteIo,
    projection: Projection,
    object: RelocObject,
}
impl<'p> Caller<'p> {
    fn build(proof: &'p VerifiedPureByteIo, companion: &Companion<'_>) -> R<Self> {
        let projection = project(proof, companion)?;
        let object = RelocObject::new(projection.input())?;
        crate::buffer_link::validate_object(
            object.bytes(),
            &[
                "rable_entry_scalar",
                "rable_io_read_byte",
                "rable_io_write_byte",
            ]
            .into(),
            &[MAIN].into(),
        )?;
        Ok(Self {
            proof,
            projection,
            object,
        })
    }
    fn bind(&self, proof: &VerifiedPureByteIo, companion: &Companion<'_>, image: &[u8]) -> R<()> {
        if !std::ptr::eq(self.proof, proof) || self.projection != project(proof, companion)? {
            return Err(err("original retained caller proof differs"));
        }
        self.object.check_binding(self.projection.input())?;
        let file =
            ElfFile64::<object_reader::Endianness>::parse(image).map_err(|why| why.to_string())?;
        if file.kind() != ObjectKind::Executable
            || file.architecture() != Architecture::X86_64
            || !file.is_little_endian()
            || file.dynamic_symbols().next().is_some()
        {
            return Err(err("linked static image shape differs"));
        }
        let symbol = |name: &str| -> R<_> {
            let mut symbols = file.symbols().filter(|s| s.name() == Ok(name));
            let s = symbols
                .next()
                .ok_or_else(|| err("linked fixed symbol absent"))?;
            if symbols.next().is_some()
                || !s.is_definition()
                || !s.is_global()
                || s.kind() != SymbolKind::Text
                || s.size() == 0
            {
                return Err(err("linked fixed symbol ambiguous/nontext"));
            }
            let section = file
                .section_by_index(
                    s.section_index()
                        .ok_or_else(|| err("linked symbol section absent"))?,
                )
                .map_err(|why| why.to_string())?;
            if section.kind() != SectionKind::Text {
                return Err(err("linked fixed symbol outside text"));
            }
            let bytes = section
                .data_range(s.address(), s.size())
                .map_err(|why| why.to_string())?
                .ok_or_else(|| err("linked fixed symbol bytes absent"))?;
            Ok((s.address(), bytes))
        };
        let (base, actual) = symbol(MAIN)?;
        let mut bytes = self.projection.text.clone();
        if bytes.len() != actual.len() {
            return Err(err("linked caller size differs"));
        }
        for c in &self.projection.calls {
            let (name, sig) =
                byte_stdio_import(c.callee).ok_or_else(|| err("linked import absent"))?;
            if sig != c.signature || actual.get(c.opcode_offset) != Some(&0xe8) {
                return Err(err("linked call shape differs"));
            }
            let (target, _) = symbol(name)?;
            let offset = base
                .checked_add(c.next_offset as u64)
                .ok_or_else(|| err("linked call PC overflow"))?;
            let distance = i32::try_from(i128::from(target) - i128::from(offset))
                .map_err(|_| err("linked call out of rel32 range"))?;
            bytes[c.opcode_offset + 1..c.next_offset].copy_from_slice(&distance.to_le_bytes());
        }
        if actual != bytes {
            return Err(err(
                "linked caller non-relocation byte or exact target differs",
            ));
        }
        companion.audit_linked_image(proof, image)
    }
}
#[derive(Debug, Eq, PartialEq)]
struct Report {
    cases: usize,
    distinct: usize,
    calls: usize,
}
fn model(
    proof: &VerifiedPureByteIo,
    caller: &Caller<'_>,
    companion: &Companion<'_>,
    image: &[u8],
) -> R<Report> {
    caller.bind(proof, companion, image)?;
    let plan = plan_byte_stdio(proof)?;
    let entry = crate::native_helper_symbol::helper_entry(image)?;
    let mut seen = BTreeSet::new();
    let mut report = Report {
        cases: 0,
        distinct: 0,
        calls: 0,
    };
    for input in (u8::MIN..=u8::MAX)
        .map(Stdin::Byte)
        .chain([Stdin::Eof, Stdin::Error])
    {
        let expected_input = match input {
            Stdin::Byte(n) => ProofReadOutcome::Byte(n),
            Stdin::Eof => ProofReadOutcome::Eof,
            Stdin::Error => ProofReadOutcome::Error,
        };
        for output in [Stdout::Success, Stdout::Error] {
            let m = proof
                .compare_own_byte_stdio_elf(image, FUEL, input, output)
                .map_err(|why| format!("own byte model {input:?}/{output:?}: {why}"))?;
            let expected = plan
                .traces()
                .iter()
                .find(|t| {
                    t.observation.read == Some(expected_input)
                        && t.observation
                            .write
                            .is_none_or(|w| w.success == (output == Stdout::Success))
                })
                .ok_or_else(|| err("expected original trace absent"))?;
            let actual = ProofNormalObservation {
                read: m.stdio.stdin.map(|s| match s {
                    Stdin::Byte(n) => ProofReadOutcome::Byte(n),
                    Stdin::Eof => ProofReadOutcome::Eof,
                    Stdin::Error => ProofReadOutcome::Error,
                }),
                write: m.stdio.stdout.map(|w| ProofWriteObservation {
                    byte: w.byte,
                    success: w.outcome == Stdout::Success,
                }),
                return_value: ProofValue::U8(
                    u8::try_from(m.stdio.elf.exit_arg)
                        .map_err(|_| err("noncanonical full exit"))?,
                ),
            };
            if actual != expected.observation
                || m.helper_entry != entry
                || usize::from(m.callback.is_some()) != usize::from(matches!(input, Stdin::Byte(_)))
                || m.stdio.stdout_byte()
                    != expected
                        .observation
                        .write
                        .and_then(|w| w.success.then_some(w.byte))
            {
                return Err(err(
                    "actual linked observation differs from original exact path",
                ));
            }
            report.cases += 1;
            report.calls += usize::from(m.callback.is_some());
            seen.insert(actual);
        }
    }
    report.distinct = seen.len();
    if seen != proof.observations().iter().copied().collect()
        || report
            != (Report {
                cases: 516,
                distinct: 514,
                calls: 512,
            })
    {
        return Err(err("incomplete original finite model coverage"));
    }
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::verify_pure_byte_io;
    use rable_mir::{
        RawModuleUnit,
        pure_byte_io::{lower_project, lower_source},
    };
    const SOURCE: &str = include_str!("../../../../examples/pure-byte-stdio/main.rb");
    const ROOT: &str = include_str!("../../../../library/uppercase_stdio_example.rb");
    fn proof(source: &str) -> VerifiedPureByteIo {
        verify_pure_byte_io(&lower_source(&rable_syntax::parse(source).unwrap()).unwrap()).unwrap()
    }
    fn checked(proof: &VerifiedPureByteIo) -> (Vec<u8>, Report) {
        let companion = Companion::build(proof).unwrap();
        let caller = Caller::build(proof, &companion).unwrap();
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("model-image");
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
        let report = model(proof, &caller, &companion, &image).unwrap();
        assert_eq!(report.distinct, 514);
        // Reject changed caller bytes, changed actual rel32 and detached proof.
        let file = ElfFile64::<object_reader::Endianness>::parse(&*image).unwrap();
        let main = file.symbols().find(|s| s.name() == Ok(MAIN)).unwrap();
        let section = file
            .section_by_index(main.section_index().unwrap())
            .unwrap();
        let (start, _) = section.file_range().unwrap();
        let offset = usize::try_from(start + main.address() - section.address()).unwrap();
        let mut bad = image.clone();
        bad[offset] ^= 1;
        assert!(model(proof, &caller, &companion, &bad).is_err());
        let mut bad = image.clone();
        bad[offset + caller.projection.calls[0].opcode_offset + 1] ^= 1;
        assert!(model(proof, &caller, &companion, &bad).is_err());
        (image, report)
    }
    #[test]
    fn actual_linked_own_byte_stdio_all_source_paths_no_launch() {
        let p = proof(SOURCE);
        let (image, report) = checked(&p);
        // A failed write produces no stdout byte, but the callback must
        // still actually return its source byte and offer it to that write.
        let failed = p
            .compare_own_byte_stdio_elf(&image, FUEL, Stdin::Byte(b'a'), Stdout::Error)
            .unwrap();
        let cb = failed.callback.unwrap();
        assert_eq!((cb.input, cb.status, cb.value), (b'a', 0, u64::from(b'A')));
        assert_eq!(failed.stdio.stdout.unwrap().byte, b'A');
        assert_eq!(failed.stdio.stdout_byte(), None);
        for input in [Stdin::Eof, Stdin::Error] {
            let terminal = p
                .compare_own_byte_stdio_elf(&image, FUEL, input, Stdout::Error)
                .unwrap();
            assert!(terminal.callback.is_none() && terminal.stdio.stdout.is_none());
        }
        // Both contracts and implementations verify; the stored image
        // computes uppercase with 32, not the other proof's 31.
        let changed = proof(&SOURCE.replace("32", "31"));
        assert!(
            changed
                .compare_own_byte_stdio_elf(&image, FUEL, Stdin::Byte(b'a'), Stdout::Error)
                .is_err()
        );
        let other = proof(SOURCE);
        let companion = Companion::build(&p).unwrap();
        let caller = Caller::build(&p, &companion).unwrap();
        assert!(model(&other, &caller, &companion, &image).is_err());
        assert_eq!(report.calls, 512);
    }
    fn modular_proof() -> VerifiedPureByteIo {
        let root = ROOT.replace("mod ascii_case;", "mod ascii_case;\nmod other;");
        let helper = r#"#[verified] #[total] fn private_map(x:u8)->u8 ensures{result==255-x}{return 255-x;}
#[verified] #[total] pub fn uppercase_ascii(x:u8)->u8 ensures{result==255-x}{return private_map(x);}"#;
        let other =
            "#[verified] #[total] pub fn uppercase_ascii(x:u8)->u8 ensures{result==x}{return x;}";
        let unit = |path: Vec<String>, source: &str, offset| RawModuleUnit {
            path,
            file: rable_syntax::parse_project_module(source).unwrap(),
            offset,
        };
        let body = lower_project(vec![
            unit(vec![], &root, 0),
            unit(vec!["ascii_case".into()], helper, 10000),
            unit(vec!["other".into()], other, 20000),
        ])
        .unwrap();
        verify_pure_byte_io(&body).unwrap()
    }
    #[test]
    fn actual_linked_own_modular_byte_stdio_selected_private_callee() {
        assert_eq!(checked(&modular_proof()).1.cases, 516);
    }
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    mod fixed_smoke {
        include!("byte_stdio_smoke.rs");
    }
}
