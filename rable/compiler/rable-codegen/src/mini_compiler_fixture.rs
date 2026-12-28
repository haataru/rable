//! Exact fixed ordinary mini compiler graph, decoded only. The existing
//! external scalar/parameterless entries are intentionally not widened.
use super::*;
use cranelift_object::object::{
    Object, ObjectSection, ObjectSymbol, RelocationKind, RelocationTarget, SectionKind, SymbolKind,
    read::elf::ElfFile64,
};
use rable_mir::{RawModuleUnit, resolve_project_modules};
use rable_semantics::{
    MiniCompilerObservation, MiniCompilerPlan, Outcome, Value, execute,
    model_closed_mini_compiler_elf,
};
use rable_syntax::parse_project_module;
use std::os::unix::fs::PermissionsExt;

const DRIVER: &str = r#"
mod outcome;
mod mini_ast;
mod mini_lexer;
mod mini_compile;
mod mini_elf;
mod mini_native;
use crate::mini_native::PreparedElf;
use crate::mini_native::OutputWord;
use crate::mini_native::prepare_source;
use crate::mini_native::word_at;
#[verified] #[total]
fn driver(src:[u64;8],used:u64)->u64 {
    let p:PreparedElf=prepare_source(src,used);
    let mut i:u64=0;
    let mut digest:u64=0;
    while i<39
        invariant {i<=39}
        decreases {39-i}
    {
        let w:OutputWord=word_at(p,i);
        digest=digest ^ w.bits;
        i=i+1;
    }
    return digest;
}
#[verified] #[total]
fn prepare(src:[u64;8],used:u64)->PreparedElf {return prepare_source(src,used);}
#[verified] #[total]
fn output(p:PreparedElf,index:u64)->OutputWord {return word_at(p,index);}
"#;

fn source_graph() -> Result<Program, String> {
    let units = [
        ("", DRIVER),
        ("outcome", include_str!("../../../library/outcome.rb")),
        ("mini_ast", include_str!("../../../library/mini_ast.rb")),
        ("mini_lexer", include_str!("../../../library/mini_lexer.rb")),
        (
            "mini_compile",
            include_str!("../../../library/mini_compile.rb"),
        ),
        ("mini_elf", include_str!("../../../library/mini_elf.rb")),
        (
            "mini_native",
            include_str!("../../../library/mini_native.rb"),
        ),
    ]
    .into_iter()
    .enumerate()
    .map(|(i, (name, source))| {
        Ok(RawModuleUnit {
            path: if name.is_empty() {
                vec![]
            } else {
                vec![name.into()]
            },
            file: parse_project_module(source).map_err(|why| format!("{name}: {why:?}"))?,
            offset: i * 100_000,
        })
    })
    .collect::<Result<Vec<_>, String>>()?;
    rable_mir::lower(&resolve_project_modules(units).map_err(|why| format!("{why:?}"))?)
        .map_err(|why| format!("{why:?}"))
}

fn unique(p: &Program, name: &str) -> Result<usize, String> {
    let mut ids = p
        .functions
        .iter()
        .enumerate()
        .filter(|(_, f)| f.name == name);
    let (id, _) = ids.next().ok_or("missing exact mini ordinary function")?;
    if ids.next().is_some() {
        return Err("duplicate exact mini ordinary function".into());
    }
    Ok(id)
}

fn shape(p: &Program) -> Result<(usize, usize, usize), String> {
    let driver = unique(p, "driver")?;
    // Resolved names derive from exact ordinary module source, not a
    // caller-selected symbol or a public mode.
    let prepare = unique(p, "__rable_module_11_mini_native_14_prepare_source")?;
    let word = unique(p, "__rable_module_11_mini_native_7_word_at")?;
    let d = &p.functions[driver];
    let a = &p.functions[prepare];
    let w = &p.functions[word];
    let ty = |f: &Function, n: usize| {
        f.params
            .get(n)
            .and_then(|i| f.locals.get(*i))
            .map(|l| l.ty.clone())
    };
    let source = Ty::Array(Box::new(Ty::U64), 8);
    if !d.total
        || !d.verified
        || !d.requires.is_empty()
        || d.ret != Ty::U64
        || d.params.len() != 2
        || ty(d, 0) != Some(source.clone())
        || ty(d, 1) != Some(Ty::U64)
        || a.params.len() != 2
        || ty(a, 0) != Some(source)
        || ty(a, 1) != Some(Ty::U64)
        || w.params.len() != 2
        || ty(w, 0) != Some(a.ret.clone())
        || ty(w, 1) != Some(Ty::U64)
        || signature_words(d)? != 9
        || signature_words(a)? != 10
        || signature_words(w)? != 10
        || aggregate_result_words(&a.ret)? != Some(8)
        || aggregate_result_words(&w.ret)? != Some(4)
    {
        return Err("unsupported exact mini ordinary ABI".into());
    }
    fn fields(t: &Ty, expected: &[(&str, Ty)]) -> bool {
        let Ty::Record { fields, .. } = t else {
            return false;
        };
        fields
            .iter()
            .map(|(name, ty)| (name.as_str(), ty.clone()))
            .eq(expected.iter().cloned())
    }
    if !fields(
        &a.ret,
        &[
            ("code", Ty::Array(Box::new(Ty::U64), 4)),
            ("used", Ty::U64),
            ("total", Ty::U64),
            ("source_error", Ty::U8),
            ("target_error", Ty::U8),
        ],
    ) || !fields(
        &w.ret,
        &[
            ("bits", Ty::U64),
            ("total", Ty::U64),
            ("source_error", Ty::U8),
            ("target_error", Ty::U8),
        ],
    ) {
        return Err("mini exact nominal result layout differs".into());
    }
    let mut calls = Vec::new();
    for b in &d.blocks {
        for s in &b.statements {
            if let Statement::Call { function, args, .. } = s {
                if args.len() != 2 {
                    return Err("mini driver call arity differs".into());
                }
                calls.push(function.as_str());
            }
        }
    }
    if calls != [a.name.as_str(), w.name.as_str()] {
        return Err(
            "mini driver must have exactly one prepare and one loop output source site".into(),
        );
    }
    Ok((driver, prepare, word))
}

fn capture_sites(
    object: &[u8],
    linked: &[u8],
    prepare: usize,
    word: usize,
    ordinary_functions: Vec<u16>,
) -> Result<MiniCompilerPlan, String> {
    let original = ElfFile64::<cranelift_object::object::Endianness>::parse(object)
        .map_err(|why| why.to_string())?;
    let image = ElfFile64::<cranelift_object::object::Endianness>::parse(linked)
        .map_err(|why| why.to_string())?;
    let mut os = original.symbols().filter(|s| s.name() == Ok("rable_main"));
    let root = os.next().ok_or("missing mini object driver")?;
    let mut ls = image.symbols().filter(|s| s.name() == Ok("rable_main"));
    let driver = ls.next().ok_or("missing mini linked driver")?;
    if os.next().is_some()
        || ls.next().is_some()
        || root.size() == 0
        || root.size() != driver.size()
        || !root.is_global()
        || !driver.is_global()
        || root.kind() != SymbolKind::Text
        || driver.kind() != SymbolKind::Text
    {
        return Err("mini driver linked symbol differs".into());
    }
    let section = original
        .section_by_index(root.section_index().ok_or("mini object driver section")?)
        .map_err(|why| why.to_string())?;
    let out_section = image
        .section_by_index(driver.section_index().ok_or("mini linked driver section")?)
        .map_err(|why| why.to_string())?;
    if section.kind() != SectionKind::Text || out_section.kind() != SectionKind::Text {
        return Err("mini driver not text".into());
    }
    let mut expected = section
        .data_range(root.address(), root.size())
        .map_err(|why| why.to_string())?
        .ok_or("mini object code missing")?
        .to_vec();
    let actual = out_section
        .data_range(driver.address(), driver.size())
        .map_err(|why| why.to_string())?
        .ok_or("mini linked code missing")?;
    let start = root
        .address()
        .checked_sub(section.address())
        .ok_or("mini object driver offset")?;
    let end = start
        .checked_add(root.size())
        .ok_or("mini object driver extent")?;
    let names = [format!("rable_fn_{prepare}"), format!("rable_fn_{word}")];
    let mut sites = [None; 2];
    for (offset, reloc) in section
        .relocations()
        .filter(|(off, _)| start <= *off && *off < end)
    {
        let at = usize::try_from(offset - start).map_err(|_| "mini relocation offset")?;
        if at == 0
            || !matches!(
                reloc.kind(),
                RelocationKind::Relative | RelocationKind::PltRelative
            )
            || reloc.size() != 32
            || reloc.has_implicit_addend()
            || expected.get(at - 1..at + 4) != Some(&[0xe8, 0, 0, 0, 0])
        {
            return Err(format!(
                "mini driver relocation not exact direct call: {reloc:?} at {at}, bytes {:?}",
                expected.get(at.saturating_sub(1)..at + 4)
            ));
        }
        let (target_section, base) = match reloc.target() {
            RelocationTarget::Symbol(id) => {
                let s = original
                    .symbol_by_index(id)
                    .map_err(|why| why.to_string())?;
                (
                    s.section_index().ok_or("mini call target undefined")?,
                    s.address(),
                )
            }
            RelocationTarget::Section(id) => {
                let s = original
                    .section_by_index(id)
                    .map_err(|why| why.to_string())?;
                (id, s.address())
            }
            _ => return Err("mini call target not closed object".into()),
        };
        let address = base
            .checked_add_signed(
                reloc
                    .addend()
                    .checked_add(4)
                    .ok_or("mini relocation addend")?,
            )
            .ok_or("mini relocation target")?;
        let mut targets = original.symbols().filter(|s| {
            s.is_definition()
                && s.kind() == SymbolKind::Text
                && s.section_index() == Some(target_section)
                && s.address() == address
        });
        let target = targets
            .next()
            .ok_or("mini relocation not exact local entry")?;
        let name = target.name().map_err(|why| why.to_string())?;
        let idx = names
            .iter()
            .position(|n| n == name)
            .ok_or("mini unexpected ordinary call target")?;
        if targets.next().is_some()
            || target.is_global()
            || sites[idx]
                .replace(u32::try_from(at - 1).map_err(|_| "mini call offset")?)
                .is_some()
        {
            return Err("mini ambiguous or repeated driver call relocation".into());
        }
        let mut linked_targets = image.symbols().filter(|s| s.name() == Ok(name));
        let linked_target = linked_targets
            .next()
            .ok_or("mini linked call target absent")?;
        let disp = i32::from_le_bytes(
            actual
                .get(at..at + 4)
                .ok_or("mini linked call displacement")?
                .try_into()
                .map_err(|_| "mini displacement width")?,
        );
        if linked_targets.next().is_some()
            || linked_target.is_global()
            || !linked_target.is_definition()
            || linked_target.kind() != SymbolKind::Text
            || target.size() != linked_target.size()
            || driver
                .address()
                .checked_add((at + 4) as u64)
                .and_then(|next| next.checked_add_signed(i64::from(disp)))
                != Some(linked_target.address())
        {
            return Err("mini linked call relocated to wrong exact helper".into());
        }
        expected[at..at + 4].copy_from_slice(&disp.to_le_bytes());
    }
    if expected != actual {
        return Err("mini linked driver differs outside admitted direct call displacements".into());
    }
    Ok(MiniCompilerPlan {
        prepare_function: u16::try_from(prepare).map_err(|_| "mini prepare id")?,
        word_function: u16::try_from(word).map_err(|_| "mini word id")?,
        prepare_site: sites[0].ok_or("mini prepare call site absent")?,
        word_site: sites[1].ok_or("mini word call site absent")?,
        ordinary_functions,
    })
}

struct Candidate {
    bytes: Vec<u8>,
    plan: MiniCompilerPlan,
}

fn candidate(proof: &VerifiedProgram) -> Result<Candidate, String> {
    let p = proof.program();
    if *p != source_graph()? {
        return Err("mini exact source/proof graph differs".into());
    }
    let (driver, prepare, word) = shape(p)?;
    // Public entry validators deliberately refuse these aggregate ABIs.
    if rable_mir::freestanding_scalar_entry(p, "driver").is_ok()
        || rable_mir::freestanding_entry(p, "driver").is_ok()
    {
        return Err("mini private model unexpectedly admitted by external entry".into());
    }
    let graph = graph_for_entry(p, &p.functions[driver], false)?;
    let ordinary_functions = graph
        .reachable
        .iter()
        .copied()
        .filter(|&id| id != driver)
        .map(|id| u16::try_from(id).map_err(|_| "mini ordinary function id overflow"))
        .collect::<Result<Vec<_>, _>>()?;
    let object = object_for_graph(
        p,
        graph,
        NativeTarget::Linux,
        |name, id| proof.check_proved(name, id),
        |name, block| proof.block_unreachable(name, block),
    )?;
    let dir = tempfile::tempdir().map_err(|why| why.to_string())?;
    let path = dir.path().join("mini-compiler-model-only");
    link(&object, &path)?;
    fs::set_permissions(&path, fs::Permissions::from_mode(0o400)).map_err(|why| why.to_string())?;
    let bytes = fs::read(&path).map_err(|why| why.to_string())?;
    let plan = capture_sites(&object, &bytes, prepare, word, ordinary_functions)?;
    if fs::read(&path).map_err(|why| why.to_string())? != bytes {
        return Err("mini retained image changed during capture".into());
    }
    Ok(Candidate { bytes, plan })
}

fn value_words(value: &Value) -> Vec<u64> {
    match value {
        Value::U64(x) => vec![*x],
        Value::U8(x) => vec![u64::from(*x)],
        Value::Array(xs) | Value::Record { fields: xs, .. } => {
            xs.iter().flat_map(value_words).collect()
        }
        _ => panic!("unsupported exact mini fixture value {value:?}"),
    }
}

fn expected(p: &Program, input: [u64; 8], used: u64) -> ([u64; 8], Vec<[u64; 4]>) {
    let args = [
        Value::Array(input.into_iter().map(Value::U64).collect()),
        Value::U64(used),
    ];
    let Outcome::Returned(prepared) = execute(p, "prepare", &args, 3_000_000) else {
        panic!("mini prepared MIR incomplete")
    };
    let packed = value_words(&prepared).try_into().expect("prepared 8 words");
    let outputs = (0..39)
        .map(|i| {
            let Outcome::Returned(v) =
                execute(p, "output", &[prepared.clone(), Value::U64(i)], 1_000_000)
            else {
                panic!("mini word MIR incomplete")
            };
            value_words(&v).try_into().expect("output 4 words")
        })
        .collect();
    (packed, outputs)
}

fn input(data: &[u8], pad: u8) -> [u64; 8] {
    assert!(data.len() <= 64);
    let mut bytes = [pad; 64];
    bytes[..data.len()].copy_from_slice(data);
    std::array::from_fn(|i| u64::from_le_bytes(bytes[i * 8..i * 8 + 8].try_into().unwrap()))
}

fn check(c: &Candidate, p: &Program, data: &[u8], used: u64, pad: u8) -> MiniCompilerObservation {
    let input = input(data, pad);
    let (prepared, words) = expected(p, input, used);
    let actual = model_closed_mini_compiler_elf(&c.bytes, 5_000_000, c.plan.clone(), input, used)
        .unwrap_or_else(|why| panic!("mini actual machine {data:?}: {why}"));
    assert_eq!(actual.prepared, prepared);
    assert_eq!(actual.words, words);
    assert_eq!(
        actual.elf.exit_arg,
        words.iter().fold(0, |acc, w| acc ^ w[0])
    );
    actual
}

fn exact_target(obs: &MiniCompilerObservation, code: &[(u8, u8)]) {
    // Independent field-oriented image construction used only as oracle.
    // The real output is read from the decoded compiler result slots.
    let extent = 184 + 8 * code.len();
    let mut want = vec![0u8; extent];
    fn put(dst: &mut [u8], at: usize, bytes: &[u8]) {
        dst[at..at + bytes.len()].copy_from_slice(bytes);
    }
    put(&mut want, 0, b"\x7fELF\x02\x01\x01");
    put(&mut want, 16, &2u16.to_le_bytes());
    put(&mut want, 18, &62u16.to_le_bytes());
    put(&mut want, 20, &1u32.to_le_bytes());
    put(&mut want, 24, &0x4000b0u64.to_le_bytes());
    put(&mut want, 32, &64u64.to_le_bytes());
    put(&mut want, 52, &64u16.to_le_bytes());
    put(&mut want, 54, &56u16.to_le_bytes());
    put(&mut want, 56, &2u16.to_le_bytes());
    put(&mut want, 64, &1u32.to_le_bytes());
    put(&mut want, 68, &5u32.to_le_bytes());
    put(&mut want, 80, &0x400000u64.to_le_bytes());
    put(&mut want, 88, &0x400000u64.to_le_bytes());
    put(&mut want, 96, &(extent as u64).to_le_bytes());
    put(&mut want, 104, &(extent as u64).to_le_bytes());
    put(&mut want, 112, &4096u64.to_le_bytes());
    put(&mut want, 120, &0x6474e551u32.to_le_bytes());
    put(&mut want, 124, &6u32.to_le_bytes());
    put(&mut want, 168, &16u64.to_le_bytes());
    put(
        &mut want,
        176,
        &[0x48, 0x83, 0xec, 0x20, 0x48, 0x89, 0xe5, 0x90],
    );
    for (i, &(op, arg)) in code.iter().enumerate() {
        let template = match op {
            1 => [0x68, arg, 0, 0, 0, 0x90, 0x90, 0x90],
            2 => [0xff, 0x75, arg * 8, 0x90, 0x90, 0x90, 0x90, 0x90],
            3 => [0x59, 0x58, 0x48, 0x01, 0xc8, 0x50, 0x90, 0x90],
            4 => [0x59, 0x58, 0x48, 0x29, 0xc8, 0x50, 0x90, 0x90],
            5 => [0x59, 0x58, 0x48, 0x0f, 0xaf, 0xc1, 0x50, 0x90],
            6 => [0x58, 0x48, 0x89, 0x45, arg * 8, 0x90, 0x90, 0x90],
            7 => [0x5f, 0xb8, 0x3c, 0, 0, 0, 0x0f, 0x05],
            _ => panic!("invalid literal oracle code"),
        };
        put(&mut want, 184 + i * 8, &template);
    }
    let bytes: Vec<_> = obs.words.iter().flat_map(|w| w[0].to_le_bytes()).collect();
    assert_eq!(&bytes[..extent], want);
    assert!(bytes[extent..].iter().all(|&b| b == 0));
    assert_eq!(obs.prepared[5], extent as u64);
    assert!(
        obs.words
            .iter()
            .all(|w| w[1] == extent as u64 && w[2] == 0 && w[3] == 0)
    );
}

// Independently assert exact emitted target bytes for literal source
// sequences and malformed diagnostics; the same linked compiler bytes
// and actual runtime source transport are reused throughout.
#[test]
fn private_mini_compiler_prepares_once_and_emits_actual_words_in_decoded_machine() {
    let p = source_graph().unwrap();
    let checked = rable_logic::verify(&p);
    let proof = checked
        .verified
        .unwrap_or_else(|| panic!("{:?}", checked.findings));
    let c = candidate(&proof).unwrap();
    let retained = c.bytes.clone();
    let a = check(&c, &p, b"return 42;", 10, 0);
    let b = check(&c, &p, b"return 6*7;", 11, 0xa5);
    let source = b"let a=7;return a*6;";
    let d = check(&c, &p, source, source.len() as u64, 0xa5);
    assert_eq!(&a.prepared[..2], &[0x0000_0000_0007_2a01, 0]);
    assert_eq!(&b.prepared[..2], &[0x0007_0005_0701_0601, 0]);
    assert_eq!(&d.prepared[..2], &[0x0601_0002_0006_0701, 0x0007_0005]);
    exact_target(&a, &[(1, 42), (7, 0)]);
    exact_target(&b, &[(1, 6), (1, 7), (5, 0), (7, 0)]);
    exact_target(&d, &[(1, 7), (6, 0), (2, 0), (1, 6), (5, 0), (7, 0)]);
    assert_ne!(a.words, b.words);
    assert_ne!(b.words, d.words);
    for obs in [&a, &b, &d] {
        assert_eq!((obs.prepared[6], obs.prepared[7]), (0, 0));
        assert_eq!(obs.words[0][0], 0x00010102464c457f);
        assert_eq!(obs.words[22][0], 0x90e5894820ec8348);
        let count = (obs.prepared[5] / 8) as usize;
        assert_eq!(obs.words[count - 1][0], 0x050f0000003cb85f);
        assert!(obs.words[count..].iter().all(|w| w[0] == 0));
    }
    // Additional runtime source programs exercise every target opcode,
    // a nonzero local slot, wrapping arithmetic, and inactive source padding.
    let source = b"return 0-1*255;";
    let wrap = check(&c, &p, source, source.len() as u64, 0xa5);
    exact_target(&wrap, &[(1, 0), (1, 1), (4, 0), (1, 255), (5, 0), (7, 0)]);
    let source = b"let d=255;let b=5;return d-b;";
    let slots = check(&c, &p, source, source.len() as u64, 0);
    exact_target(
        &slots,
        &[
            (1, 255),
            (6, 3),
            (1, 5),
            (6, 1),
            (2, 3),
            (2, 1),
            (4, 0),
            (7, 0),
        ],
    );
    let source = b"return 1+2*3;";
    let add = check(&c, &p, source, source.len() as u64, 0xff);
    exact_target(&add, &[(1, 1), (1, 2), (3, 0), (1, 3), (5, 0), (7, 0)]);
    let same = check(&c, &p, b"return 42;", 10, 0xa5);
    assert_eq!(same.prepared, a.prepared);
    assert_eq!(same.words, a.words);
    // Source/proof and aggregate ABI mismatches are rejected before object output.
    let unrelated = rable_mir::lower(
        &rable_syntax::parse("#[verified] #[total] fn main()->u64 {return 1;}").unwrap(),
    )
    .unwrap();
    let unrelated_proof = rable_logic::verify(&unrelated).verified.unwrap();
    assert!(
        matches!(candidate(&unrelated_proof),Err(why) if why=="mini exact source/proof graph differs")
    );
    let mut wrong_abi = p.clone();
    let driver = unique(&wrong_abi, "driver").unwrap();
    wrong_abi.functions[driver].ret = Ty::U8;
    assert!(shape(&wrong_abi).is_err());
    let negative = check(&c, &p, b"return a;", 9, 0);
    assert_eq!((negative.prepared[6], negative.prepared[7]), (2, 0));
    assert!(negative.words.iter().all(|w| *w == [0, 0, 2, 0]));
    let overflow = check(&c, &p, b"", u64::MAX, 0);
    assert!(overflow.words.iter().all(|w| *w == [0, 0, 6, 0]));
    let mut wrong = c.plan.clone();
    wrong.word_site = wrong.prepare_site;
    assert!(
        model_closed_mini_compiler_elf(&c.bytes, 5_000_000, wrong, input(b"return 42;", 0), 10)
            .is_err()
    );
    let mut wrong = c.plan.clone();
    std::mem::swap(&mut wrong.prepare_function, &mut wrong.word_function);
    assert!(
        model_closed_mini_compiler_elf(&c.bytes, 5_000_000, wrong, input(b"return 42;", 0), 10)
            .is_err()
    );
    let mut wrong = c.plan.clone();
    wrong
        .ordinary_functions
        .retain(|&id| id != wrong.prepare_function);
    assert!(
        model_closed_mini_compiler_elf(&c.bytes, 5_000_000, wrong, input(b"return 42;", 0), 10)
            .is_err()
    );
    assert_eq!(c.bytes, retained);
}

// Separate fixed two-root ordinary component for the private path driver.
// This is the same exact source/proof/ABI as the model-only mini compiler,
// but has two known linker symbols instead of a process entry. No public
// aggregate entry, raw caller-selected graph or object bytes are accepted.
pub(super) struct MiniPathHelpers {
    object: Vec<u8>,
    proof: VerifiedProgram,
    ordinary_functions: Vec<u16>,
    prepare_function: u16,
    word_function: u16,
}
impl MiniPathHelpers {
    pub(super) fn checked_object(&self) -> &[u8] {
        &self.object
    }
    pub(super) fn ordinary_functions(&self) -> &[u16] {
        &self.ordinary_functions
    }
    pub(super) fn prepare_function(&self) -> u16 {
        self.prepare_function
    }
    pub(super) fn word_function(&self) -> u16 {
        self.word_function
    }
    pub(super) fn proof(&self) -> &VerifiedProgram {
        &self.proof
    }
}

fn validate_path_helpers(bytes: &[u8], ordinary_functions: &[u16]) -> Result<(), String> {
    use cranelift_object::object::{Architecture, ObjectKind};
    let file = ElfFile64::<cranelift_object::object::Endianness>::parse(bytes)
        .map_err(|why| why.to_string())?;
    if file.kind() != ObjectKind::Relocatable
        || file.architecture() != Architecture::X86_64
        || !file.is_64()
        || !file.is_little_endian()
        || file.dynamic_symbols().next().is_some()
    {
        return Err("mini path helpers require static little-endian x86-64 ET_REL".into());
    }
    let expected_locals: BTreeSet<_> = ordinary_functions
        .iter()
        .map(|id| format!("rable_fn_{id}"))
        .collect();
    if expected_locals.len() != ordinary_functions.len()
        || ordinary_functions.iter().any(|&id| id >= 256)
    {
        return Err("mini path ordinary closure ids differ".into());
    }
    let expected_exports = BTreeSet::from(["rable_mini_path_prepare", "rable_mini_path_word_at"]);
    let mut locals = BTreeSet::new();
    let mut exports = BTreeSet::new();
    for section in file.sections() {
        let name = section.name().map_err(|why| why.to_string())?;
        if matches!(name, ".interp" | ".dynamic" | ".dynsym" | ".dynstr") {
            return Err("mini path helper has dynamic section".into());
        }
        for (_, reloc) in section.relocations() {
            match reloc.target() {
                RelocationTarget::Symbol(id) => {
                    if file
                        .symbol_by_index(id)
                        .map_err(|why| why.to_string())?
                        .is_undefined()
                    {
                        return Err("mini path helper relocation unresolved".into());
                    }
                }
                RelocationTarget::Section(id) => {
                    file.section_by_index(id).map_err(|why| why.to_string())?;
                }
                _ => return Err("mini path helper relocation outside closed object".into()),
            }
        }
    }
    for symbol in file.symbols() {
        let name = symbol.name().map_err(|why| why.to_string())?;
        if symbol.is_undefined() {
            if symbol.index().0 == 0 && name.is_empty() {
                continue;
            }
            return Err(format!("mini path helper unresolved import: {name}"));
        }
        if symbol.is_weak() {
            return Err("mini path helper weak symbol denied".into());
        }
        if symbol.is_global() || symbol.kind() == SymbolKind::Text {
            let code = symbol.kind() == SymbolKind::Text
                && symbol.is_definition()
                && symbol.size() > 0
                && symbol
                    .section_index()
                    .and_then(|id| file.section_by_index(id).ok())
                    .is_some_and(|s| s.kind() == SectionKind::Text);
            if !code {
                return Err(format!("unexpected mini path helper definition: {name}"));
            }
            if symbol.is_global() {
                if !expected_exports.contains(name) || !exports.insert(name) {
                    return Err(format!(
                        "unexpected/repeated mini path helper export: {name}"
                    ));
                }
            } else if !expected_locals.contains(name) || !locals.insert(name.to_owned()) {
                return Err(format!(
                    "unexpected/repeated mini path helper local function: {name}"
                ));
            }
        }
    }
    if exports != expected_exports || locals != expected_locals {
        return Err("mini path helper exact export/local closure incomplete".into());
    }
    Ok(())
}

pub(super) fn build_mini_path_helpers() -> Result<MiniPathHelpers, String> {
    let source = source_graph()?;
    let checked = rable_logic::verify(&source);
    let proof = checked.verified.ok_or_else(|| {
        format!(
            "mini path ordinary source not verified: {:?}",
            checked.findings
        )
    })?;
    let p = proof.program();
    if *p != source {
        return Err("mini path helpers lost exact verified source graph".into());
    }
    let (driver, prepare, word) = shape(p)?;
    let mut graph = graph_for_entry(p, &p.functions[prepare], true)?;
    let other = graph_for_entry(p, &p.functions[word], true)?;
    if graph.edges != other.edges || graph.order != other.order {
        return Err("mini path exact two-root graph metadata differs".into());
    }
    graph.reachable.extend(other.reachable);
    if graph.reachable.contains(&driver)
        || !graph.reachable.contains(&prepare)
        || !graph.reachable.contains(&word)
    {
        return Err("mini path helper closure includes driver or lacks root".into());
    }
    let ordinary_functions = graph
        .reachable
        .iter()
        .copied()
        .filter(|&id| id != prepare && id != word)
        .map(|id| u16::try_from(id).map_err(|_| "mini path ordinary id overflow"))
        .collect::<Result<Vec<_>, _>>()?;
    let object = object_for_graph(
        p,
        graph,
        NativeTarget::MiniPathHelpers { prepare, word },
        |name, id| proof.check_proved(name, id),
        |name, block| proof.block_unreachable(name, block),
    )?;
    validate_path_helpers(&object, &ordinary_functions)?;
    Ok(MiniPathHelpers {
        object,
        proof,
        ordinary_functions,
        prepare_function: u16::try_from(prepare).map_err(|_| "mini path prepare id")?,
        word_function: u16::try_from(word).map_err(|_| "mini path word id")?,
    })
}

#[test]
fn private_mini_path_helpers_exact_two_export_object_without_launch() {
    let helpers = build_mini_path_helpers().unwrap();
    let (_, prepare, word) = shape(helpers.proof().program()).unwrap();
    assert_eq!(usize::from(helpers.prepare_function()), prepare);
    assert_eq!(usize::from(helpers.word_function()), word);
    assert!(
        !helpers
            .ordinary_functions()
            .contains(&helpers.prepare_function())
    );
    assert!(
        !helpers
            .ordinary_functions()
            .contains(&helpers.word_function())
    );
    validate_path_helpers(helpers.checked_object(), helpers.ordinary_functions()).unwrap();
    let mut damaged = helpers.checked_object().to_vec();
    let needle = b"rable_mini_path_word_at\0";
    let at = damaged
        .windows(needle.len())
        .position(|v| v == needle)
        .unwrap();
    damaged[at] = b'x';
    assert!(validate_path_helpers(&damaged, helpers.ordinary_functions()).is_err());
    let mut wrong = helpers.ordinary_functions().to_vec();
    wrong.push(helpers.prepare_function());
    assert!(validate_path_helpers(helpers.checked_object(), &wrong).is_err());
}
