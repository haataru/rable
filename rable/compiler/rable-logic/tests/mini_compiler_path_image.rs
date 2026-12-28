//! One exact Rable compiler project, multiple supplied modeled source files.
//! All output comes from admitted Rable callbacks. The independent oracle
//! only inspects the observed bytes and models their limited instruction
//! semantics; it never creates an image or starts a process.
use rable_logic::file_fold::{
    PathBufferEvaluationError, PathImageEvaluationError, PathImageObservation, VerifiedPathImage,
    verify_path_image,
};
use rable_mir::pure_file_fold::{
    PathImageModuleSource, lower_path_image_project, lower_path_image_standalone,
};
use rable_mir::{RawModuleUnit, resolve_project_modules};
use rable_semantics::path_file_report_reference::{
    Close, Completion, CreateNew, InputTerminal, Owner, Read, ReadOpen, Schedule, Stage, Transport,
    Write,
};
use rable_syntax::parse_project_module;
use std::sync::OnceLock;

const ROOT: &str = r#"
mod outcome; mod mini_ast; mod mini_lexer; mod mini_compile; mod mini_elf; mod mini_native;
use crate::mini_compile::Program;
use crate::mini_compile::compile as compile_source;
use crate::mini_elf::ImageWord;
use crate::mini_elf::pack as pack_source;
use crate::mini_elf::emit_word as emit_source;
#[verified] #[total]
fn compile(src:[u64;8],used:u64)->Program
    ensures {result.used<=32 && result.error<=7}
    ensures {(result.error==6)==(used>64)}
    ensures {result.error==0 || result.used==0}
{return compile_source(src,used);}
#[verified] #[total]
fn pack(words:[u16;16])->[u64;4] {return pack_source(words);}
#[verified] #[total]
fn emit_word(code:[u64;4],used:u64,index:u64)->ImageWord
    ensures {result.total<=312}
    ensures {result.error==0 || (result.total==0 && result.bits==0)}
    ensures {index<(result.total>>3) || result.bits==0}
{return emit_source(code,used,index);}
"#;

fn modules() -> Vec<PathImageModuleSource> {
    let files = [
        ("", ROOT),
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
    ];
    files
        .into_iter()
        .map(|(name, source)| PathImageModuleSource {
            path: if name.is_empty() {
                vec![]
            } else {
                vec![name.into()]
            },
            source: source.to_owned(),
        })
        .collect()
}

fn make() -> &'static VerifiedPathImage {
    static PROOF: OnceLock<VerifiedPathImage> = OnceLock::new();
    PROOF.get_or_init(|| {
        let modules = modules();
        let plan = lower_path_image_project(&modules).expect("exact compiler project projection");
        assert_eq!(plan.project_modules(), Some(modules.as_slice()));
        let entries = plan.checked_entries().unwrap();
        let calls = entries
            .compile
            .blocks
            .iter()
            .flat_map(|b| &b.statements)
            .filter_map(|s| match s {
                rable_mir::Statement::Call { function, .. } => Some(function.as_str()),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(calls, ["compile"]);
        let frontend = plan
            .projection()
            .functions
            .iter()
            .find(|f| f.name == "compile")
            .unwrap();
        let actual_calls = frontend
            .blocks
            .iter()
            .flat_map(|b| &b.statements)
            .filter_map(|s| match s {
                rable_mir::Statement::Call { function, .. } => Some(function.as_str()),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(actual_calls.len(), 1);
        assert!(actual_calls[0].contains("mini_compile"));
        verify_path_image(&plan).expect("all concrete compiler/project callback contracts")
    })
}

fn schedule<'a>(reads: &'a [Read<'a>], writes: &'a [Write]) -> Schedule<'a> {
    Schedule {
        input_path: b"unit.rb",
        output_path: b"image.bin",
        open: Some(ReadOpen::Opened),
        reads,
        reader_close: Some(Close::Closed),
        create: Some(CreateNew::Created),
        writes,
        writer_close: Some(Close::Closed),
    }
}
fn reads(src: &[u8], split: usize) -> Vec<Read<'_>> {
    src.chunks(split)
        .map(Read::Data)
        .chain([Read::Eof])
        .collect()
}
fn writes(n: usize) -> Vec<Write> {
    (0..n / 8)
        .flat_map(|_| [Write::Progress(3), Write::Progress(5)])
        .collect()
}
type Instruction = (u8, u8);
const LITERAL: &[Instruction] = &[(1, 42), (7, 0)];
const PRODUCT: &[Instruction] = &[(1, 7), (6, 0), (2, 0), (1, 6), (5, 0), (7, 0)];
const NEGATIVE: &[Instruction] = &[(1, 0), (1, 1), (4, 0), (7, 0)];
const WRAPPING: &[Instruction] = &[(1, 255), (1, 255), (5, 0), (1, 7), (3, 0), (7, 0)];
const BINDINGS: &[Instruction] = &[
    (1, 3),
    (6, 3),
    (2, 3),
    (1, 4),
    (3, 0),
    (6, 2),
    (2, 2),
    (2, 3),
    (5, 0),
    (7, 0),
];
const FULL_AST: &[Instruction] = &[
    (1, 1),
    (6, 0),
    (2, 0),
    (1, 2),
    (3, 0),
    (1, 3),
    (3, 0),
    (1, 4),
    (3, 0),
    (7, 0),
];

fn bytecode(instructions: &[Instruction]) -> Vec<u8> {
    instructions
        .iter()
        .flat_map(|&(op, arg)| [op, arg])
        .collect()
}
fn numeric_field<const N: usize>(bytes: &[u8], at: usize) -> [u8; N] {
    bytes[at..at + N].try_into().unwrap()
}
fn u16_at(b: &[u8], at: usize) -> u16 {
    u16::from_le_bytes(numeric_field(b, at))
}
fn u32_at(b: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(numeric_field(b, at))
}
fn u64_at(b: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(numeric_field(b, at))
}

// Field-oriented independent format check: checks every header byte,
// exact two program headers, entry, executable extent, and NX stack.
fn text(image: &[u8]) -> &[u8] {
    assert!((200..=312).contains(&image.len()) && image.len().is_multiple_of(8));
    assert_eq!(
        &image[..16],
        &[0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    );
    assert_eq!(
        (u16_at(image, 16), u16_at(image, 18), u32_at(image, 20)),
        (2, 62, 1)
    );
    assert_eq!(u64_at(image, 24), 0x400000 + 176);
    assert_eq!(
        (u64_at(image, 32), u64_at(image, 40), u32_at(image, 48)),
        (64, 0, 0)
    );
    assert_eq!(
        (u16_at(image, 52), u16_at(image, 54), u16_at(image, 56)),
        (64, 56, 2)
    );
    assert_eq!(
        (u16_at(image, 58), u16_at(image, 60), u16_at(image, 62)),
        (0, 0, 0)
    );
    let ph = &image[64..120];
    assert_eq!((u32_at(ph, 0), u32_at(ph, 4)), (1, 5));
    assert_eq!(
        (u64_at(ph, 8), u64_at(ph, 16), u64_at(ph, 24)),
        (0, 0x400000, 0x400000)
    );
    assert_eq!(
        (u64_at(ph, 32), u64_at(ph, 40), u64_at(ph, 48)),
        (image.len() as u64, image.len() as u64, 4096)
    );
    let stack = &image[120..176];
    assert_eq!((u32_at(stack, 0), u32_at(stack, 4)), (0x6474e551, 6));
    assert!(stack[8..48].iter().all(|&b| b == 0));
    assert_eq!(u64_at(stack, 48), 16);
    &image[176..]
}

// Decode exact straight-line x86 bytes, not a bytecode evaluator masquerading
// as native execution. Every opcode and padding byte are checked; model
// local slots and operand stack separately, and return full exit arg.
fn decode(image: &[u8]) -> (Vec<Instruction>, u64) {
    let text = text(image);
    assert_eq!(
        &text[..8],
        &[0x48, 0x83, 0xec, 0x20, 0x48, 0x89, 0xe5, 0x90]
    );
    let (words, tail) = text[8..].as_chunks::<8>();
    assert!(tail.is_empty());
    let mut locals = [None; 4];
    let mut operands = Vec::<u64>::new();
    let mut decoded = vec![];
    for (i, w) in words.iter().enumerate() {
        match w {
            [0x68, n, 0, 0, 0, 0x90, 0x90, 0x90] => {
                decoded.push((1, *n));
                operands.push(u64::from(*n));
            }
            [0xff, 0x75, displacement, 0x90, 0x90, 0x90, 0x90, 0x90] => {
                assert!(*displacement <= 24 && displacement % 8 == 0);
                let slot = displacement / 8;
                decoded.push((2, slot));
                operands.push(locals[usize::from(slot)].expect("initialized local"));
            }
            [0x58, 0x48, 0x89, 0x45, displacement, 0x90, 0x90, 0x90] => {
                assert!(*displacement <= 24 && displacement % 8 == 0);
                let slot = displacement / 8;
                decoded.push((6, slot));
                assert_eq!(operands.len(), 1);
                assert!(
                    locals[usize::from(slot)]
                        .replace(operands.pop().unwrap())
                        .is_none()
                );
            }
            [0x59, 0x58, 0x48, 0x01, 0xc8, 0x50, 0x90, 0x90]
            | [0x59, 0x58, 0x48, 0x29, 0xc8, 0x50, 0x90, 0x90]
            | [0x59, 0x58, 0x48, 0x0f, 0xaf, 0xc1, 0x50, 0x90] => {
                let rhs = operands.pop().unwrap();
                let lhs = operands.pop().unwrap();
                let (op, value) = match w[3] {
                    0x01 => (3, lhs.wrapping_add(rhs)),
                    0x29 => (4, lhs.wrapping_sub(rhs)),
                    0x0f => (5, lhs.wrapping_mul(rhs)),
                    _ => unreachable!(),
                };
                decoded.push((op, 0));
                operands.push(value);
            }
            [0x5f, 0xb8, 0x3c, 0, 0, 0, 0x0f, 0x05] => {
                assert_eq!(i + 1, words.len());
                assert_eq!(operands.len(), 1);
                decoded.push((7, 0));
                return (decoded, operands[0]);
            }
            _ => panic!("unrecognized exact target instruction {w:?}"),
        }
        assert!(operands.len() <= 16);
    }
    panic!("missing final exit")
}

fn exact_compile(r: &PathImageObservation, src: &[u8], instructions: &[Instruction]) {
    let c = r.compile.as_ref().expect("one compiler result observed");
    assert_eq!(c.error, 0);
    assert_eq!(c.input_used, src.len() as u64);
    let input = c
        .input_words
        .iter()
        .flat_map(|w| w.to_le_bytes())
        .collect::<Vec<_>>();
    assert_eq!(&input[..src.len()], src);
    assert!(input[src.len()..].iter().all(|&b| b == 0));
    let expected = bytecode(instructions);
    assert_eq!(c.output_used, expected.len() as u64);
    let code = c
        .output_words
        .iter()
        .flat_map(|w| w.to_le_bytes())
        .collect::<Vec<_>>();
    assert_eq!(&code[..expected.len()], expected);
    assert!(code[expected.len()..].iter().all(|&b| b == 0));
    let packed = r.packed.expect("one prepared bytecode image");
    assert_eq!(
        packed
            .iter()
            .flat_map(|w| w.to_le_bytes())
            .collect::<Vec<_>>(),
        code
    );
    let proposal = r.transport.proposed.as_ref().expect("staged before create");
    assert_eq!(proposal.len(), 184 + 8 * instructions.len());
    assert_eq!(r.words.len(), 39);
    for (i, w) in r.words.iter().enumerate() {
        assert_eq!(
            (w.index, w.total, w.error),
            (i as u64, proposal.len() as u64, 0)
        );
        assert_eq!(
            w.bits.to_le_bytes().as_slice(),
            proposal.get(i * 8..i * 8 + 8).unwrap_or(&[0; 8])
        );
    }
}

#[test]
fn actual_compiler_path_image_same_verified_project_distinct_runtime_sources() {
    let proof = make();
    let mut boundary = [b' '; 64];
    boundary[47..57].copy_from_slice(b"return 42;");
    let cases: [(&[u8], &[Instruction], u64, u8); 7] = [
        (b"return 42;", LITERAL, 42, 42),
        (b"let a=7;return a*6;", PRODUCT, 42, 42),
        (b"return 0-1;", NEGATIVE, u64::MAX, 255),
        (b"return 255*255+7;", WRAPPING, 65_032, 8),
        (b"let d=3;let c=d+4;return c*d;", BINDINGS, 21, 21),
        (b"let a=1;return a+2+3+4;", FULL_AST, 10, 10),
        (&boundary, LITERAL, 42, 42),
    ];
    let mut equal_result_images = vec![];
    for (src, instructions, full, low) in cases {
        let n = 184 + 8 * instructions.len();
        let reply = writes(n);
        for size in [1, 7, 16] {
            let read = reads(src, size);
            let r = proof.interpret(schedule(&read, &reply)).unwrap();
            assert_eq!(r.transport.completion, Completion::Returned(0));
            assert_eq!(r.transport.acquired, src);
            assert!(
                r.transport.computation_attempted
                    && r.transport.reader_retired
                    && r.transport.writer_retired
                    && r.transport.created
            );
            assert_eq!(r.transport.owner, Owner::None);
            exact_compile(&r, src, instructions);
            assert_eq!(
                r.transport.delivered,
                r.transport.proposed.as_ref().unwrap().as_slice()
            );
            assert!(r.transport.writes.iter().all(|w| w.requested.len() <= 8));
            let (decoded, result) = decode(&r.transport.delivered);
            assert_eq!(decoded, instructions);
            assert_eq!((result, result as u8), (full, low));
            if size == 7 && full == 42 {
                equal_result_images.push(r.transport.delivered);
            }
        }
    }
    assert_eq!(equal_result_images.len(), 3);
    assert_ne!(equal_result_images[0], equal_result_images[1]);
    assert_eq!(equal_result_images[0], equal_result_images[2]);
}

#[test]
fn malformed_source_and_acquisition_errors_never_create_target() {
    let proof = make();
    for (src, error) in [
        (&b"return 1"[..], 1),
        (b"return a;", 2),
        (b"let a=1;let a=2;return a;", 3),
        (b"return 1+2+3+4+5;", 4),
        (b"return 1/2;", 5),
        (b"return 256;", 5),
    ] {
        let read = reads(src, 7);
        let r = proof.interpret(schedule(&read, &[])).unwrap();
        assert_eq!(
            r.transport.completion,
            Completion::Computation(PathImageEvaluationError::Compile(
                PathBufferEvaluationError::Compiler(error)
            ))
        );
        assert!(r.transport.reader_retired && r.transport.computation_attempted);
        assert!(
            r.transport.create.is_none() && !r.transport.created && r.transport.proposed.is_none()
        );
        assert!(r.transport.delivered.is_empty() && r.transport.writes.is_empty());
        let c = r.compile.unwrap();
        assert_eq!((c.error, c.output_used), (error, 0));
        assert_eq!(c.output_words, [0; 16]);
        assert!(r.packed.is_none() && r.words.is_empty());
    }
    let long = [b' '; 65];
    let mut read = long[..64].chunks(16).map(Read::Data).collect::<Vec<_>>();
    read.push(Read::Data(&long[64..]));
    let r = proof.interpret(schedule(&read, &[])).unwrap();
    assert_eq!(
        r.transport.completion,
        Completion::Transport(Transport::TooLong)
    );
    assert_eq!(r.transport.input_terminal, Some(InputTerminal::TooLong));
    assert_eq!(r.transport.acquired, &long[..64]);
    assert!(r.transport.reads.last().unwrap().probe);
    assert!(r.compile.is_none() && r.packed.is_none() && r.words.is_empty());
    assert!(!r.transport.created && !r.transport.computation_attempted);
    let read = reads(b"return 42;", 7);
    let mut s = schedule(&read, &[]);
    s.reader_close = Some(Close::Error);
    let r = proof.interpret(s).unwrap();
    assert_eq!(
        r.transport.completion,
        Completion::Transport(Transport::ReaderCloseError)
    );
    assert!(r.compile.is_none() && r.words.is_empty() && !r.transport.created);
    let mut s = schedule(&read, &[]);
    s.output_path = s.input_path;
    let r = proof.interpret(s).unwrap();
    assert_eq!(
        r.transport.completion,
        Completion::Transport(Transport::SamePath)
    );
    assert!(r.compile.is_none() && !r.transport.computation_attempted && !r.transport.created);
}

#[test]
fn immutable_staged_image_no_clobber_and_partial_output_have_exact_prefix() {
    let proof = make();
    let src = b"let a=7;return a*6;";
    let read = reads(src, 7);
    let complete_writes = writes(232);
    let complete = proof.interpret(schedule(&read, &complete_writes)).unwrap();
    assert_eq!(complete.transport.completion, Completion::Returned(0));
    exact_compile(&complete, src, PRODUCT);
    let image = complete.transport.delivered;
    for pos in [0, 1, 7, 8, 183, 184, 231] {
        let mut partial = vec![Write::Progress(1); pos];
        partial.push(Write::ZeroProgress);
        let r = proof.interpret(schedule(&read, &partial)).unwrap();
        exact_compile(&r, src, PRODUCT);
        assert_eq!(
            r.transport.completion,
            Completion::Transport(Transport::WriteZeroProgress)
        );
        assert_eq!(r.transport.proposed.as_ref(), Some(&image));
        assert_eq!(r.transport.delivered, &image[..pos]);
        assert!(r.transport.created && r.transport.reader_retired && r.transport.writer_retired);
        assert_eq!(r.transport.owner, Owner::None);
    }
    let mut s = schedule(&read, &[]);
    s.create = Some(CreateNew::Exists);
    let r = proof.interpret(s).unwrap();
    exact_compile(&r, src, PRODUCT);
    assert_eq!(
        r.transport.completion,
        Completion::Transport(Transport::OutputExists)
    );
    assert!(
        !r.transport.created && r.transport.delivered.is_empty() && r.transport.writes.is_empty()
    );
    let mut s = schedule(&read, &[]);
    s.create = None;
    let r = proof.interpret(s).unwrap();
    exact_compile(&r, src, PRODUCT);
    assert_eq!(
        r.transport.completion,
        Completion::Missing(Stage::CreateNew)
    );
    assert!(!r.transport.created && r.transport.delivered.is_empty());
}

#[test]
fn raw_compiler_project_identity_and_old_standalone_boundary_are_exact() {
    let source = modules();
    let plan = lower_path_image_project(&source).unwrap();
    let units = source
        .iter()
        .enumerate()
        .map(|(i, m)| RawModuleUnit {
            path: m.path.clone(),
            offset: i * 100_000,
            file: parse_project_module(&m.source).unwrap(),
        })
        .collect();
    let resolved = resolve_project_modules(units).unwrap();
    assert!(lower_path_image_standalone(&resolved).is_err());
    let mut commented = source.clone();
    commented[1]
        .source
        .push_str("\n// Original module identity differs, even though its behavior does not.\n");
    let other = lower_path_image_project(&commented).unwrap();
    assert_ne!(plan, other);
    assert_eq!(other.project_modules(), Some(commented.as_slice()));
    let mut duplicate = source.clone();
    duplicate.push(source[0].clone());
    assert!(lower_path_image_project(&duplicate).is_err());
    let missing_root = source[1..].to_vec();
    assert!(lower_path_image_project(&missing_root).is_err());
    let mut unverified = source.clone();
    let ast = unverified
        .iter_mut()
        .find(|m| m.path == ["mini_ast"])
        .unwrap();
    let normalized = ast.source.replace("\r\n", "\n");
    let changed = normalized.replace(
        "#[verified]\n#[total]\npub fn append",
        "#[total]\npub fn append",
    );
    assert_ne!(changed, normalized);
    ast.source = changed;
    assert!(lower_path_image_project(&unverified).is_err());
}
