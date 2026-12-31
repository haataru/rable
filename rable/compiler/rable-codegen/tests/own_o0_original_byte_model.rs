#![cfg(all(
    feature = "own-o0-original-byte-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
use rable_codegen::{OwnO0OriginalByteModelMode as Mode, model_own_original_byte_buffer};
use rable_logic::VerifiedByteBuffer;

fn proof(source: &str) -> VerifiedByteBuffer {
    let (function, allowed) = rable_mir::ownership::byte_buffer::lower_source_multi(
        &rable_syntax::parse(source).unwrap(),
    )
    .unwrap();
    rable_logic::verify_byte_buffer_multi(&function, &allowed).unwrap()
}

const CLOSED: &str = include_str!("../../rable-mir/tests/fixtures/byte-buffer/closed-main.rb");
const APPEND: &str = include_str!("../../rable-mir/tests/fixtures/byte-buffer/string-append.rb");
const OWNING: &str = include_str!("../../rable-mir/tests/fixtures/byte-buffer/owning-result.rb");
const ECHO: &str = include_str!("../../rable-mir/tests/fixtures/stdio/echo-byte.rb");

fn owner_io() -> String {
    ECHO.replace("effects [Io]", "effects [Io, Alloc]").replace(
        "let mut byte:",
        "let mut v: Vec<u8> = vec_empty::<u8>(); vec_drop(v); let mut byte:",
    )
}
fn utf8_append() -> String {
    APPEND.replace(
        "let mut left: String",
        "let valid: bool = vec_utf8_valid(&a); let mut left: String",
    )
}
fn append_io(source: &str) -> String {
    source.replace("effects [Alloc]", "effects [Alloc, Io]")
        .replace("let appended: bool = string_try_append(&mut left, &right);", "let appended: bool = string_try_append(&mut left, &right); let sent: bool = io_write_byte(7);")
}

#[test]
fn original_byte_normal_model_all_nine_source_selected_modes_no_launch() {
    // The test crate links the ordinary library, not cfg(test) producer.
    // These are the earlier exact original held-model fixtures.
    let utf8_io = owner_io().replace(
        "vec_drop(v);",
        "let valid: bool = vec_utf8_valid(&v); vec_drop(v);",
    );
    for (mode, source, full, missing, policies, functions, fields) in [
        (Mode::Plain, CLOSED.into(), 2, 1, 2, 8, 165),
        (Mode::PlainIo, owner_io(), 514, 257, 1032, 10, 165),
        (Mode::Utf8, OWNING.into(), 2, 1, 2, 9, 186),
        (Mode::Utf8Append, utf8_append(), 6, 5, 2, 11, 243),
        (Mode::BulkOnly, APPEND.into(), 6, 5, 2, 10, 222),
        (Mode::PureIo, ECHO.into(), 514, 257, 516, 2, 0),
        (Mode::Utf8Io, utf8_io, 514, 257, 1032, 11, 186),
        (Mode::BulkIo, append_io(APPEND), 12, 11, 1032, 12, 222),
        (
            Mode::Utf8AppendIo,
            append_io(&utf8_append()),
            12,
            11,
            1032,
            13,
            243,
        ),
    ] {
        let p = proof(&source);
        let report = model_own_original_byte_buffer(&p).unwrap();
        assert_eq!(report.mode, mode);
        assert_eq!(
            (
                report.complete_histories,
                report.missing_histories,
                report.deterministic_policy_rows
            ),
            (full, missing, policies)
        );
        assert_eq!(p.normal_paths(), full);
        assert_eq!(report.support_functions, functions);
        assert_eq!(
            report.relative_text_relocations
                + report.absolute_text_relocations
                + report.signed_absolute_text_relocations,
            fields
        );
        assert_eq!(report.original_unwind_references, functions);
        assert_eq!(
            report.state_bytes,
            if mode == Mode::PureIo { 0 } else { 520 }
        );
        assert!(report.completed_instructions > 0 && report.semantic_alignment_gaps > 0);
        if matches!(mode, Mode::Utf8Append | Mode::Utf8AppendIo) {
            assert!(report.utf8_true_calls > 0 && report.utf8_false_calls == 0);
        }
        if matches!(mode, Mode::BulkOnly | Mode::BulkIo | Mode::Utf8AppendIo) {
            assert!(report.storage_writes > 0 && report.storage_releases > 0);
        }
        println!(
            "normal original-byte summary {mode:?}: {full}+{missing} histories, {policies} policies, {functions} support functions, {fields} fields"
        );
    }
}

#[test]
fn original_byte_normal_model_refuses_limits_and_no_support_before_producer() {
    let too_large = append_io(&utf8_append())
        .replace("vec_try_reserve(&mut a, 1)", "vec_try_reserve(&mut a, 65)");
    let failure = model_own_original_byte_buffer(&proof(&too_large)).unwrap_err();
    assert!(
        failure.contains("fixed allocation extent exceeded"),
        "{failure}"
    );
    // The original source lowerer requires actual Alloc/Io effects; a
    // no-support source cannot pass it. The library nevertheless accepts
    // verified MIR directly, so independently verify a scalar-only
    // BufferFunction and require rejection before either producer.
    use rable_mir::ownership::byte_buffer::{Block, BufferFunction, Exit, LocalType, Operand};
    let scalar_source = rable_syntax::parse(
        "#[verified] fn main()->u8 effects [Alloc] ensures { result == 42 } { return 42; }",
    )
    .unwrap();
    assert!(rable_mir::ownership::byte_buffer::lower_source_multi(&scalar_source).is_err());
    let function = BufferFunction {
        locals: vec![],
        params: vec![],
        return_type: Some(LocalType::U8),
        entry: 0,
        blocks: vec![Block {
            ops: vec![],
            exit: Exit::Return(Some(Operand::U8(42))),
        }],
    };
    let scalar =
        rable_logic::verify_byte_buffer_multi(&function, &[Some(Operand::U8(42))]).unwrap();
    let failure = model_own_original_byte_buffer(&scalar).unwrap_err();
    assert!(failure.contains("mode not admitted"), "{failure}");
}
