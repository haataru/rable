#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use cranelift_object::object::{Object, ObjectSymbol, read::elf::ElfFile64};
use std::{
    fs,
    io::Write,
    path::Path,
    process::{Command, Stdio},
};

fn prepare(source: &str) -> Result<rable_logic::VerifiedByteBuffer, String> {
    let program = rable_syntax::parse(source).map_err(|e| format!("{e:?}"))?;
    let (function, allowed) =
        rable_mir::byte_buffer::lower_source_multi(&program).map_err(|e| format!("{e:?}"))?;
    rable_logic::verify_byte_buffer_multi(&function, &allowed).map_err(|e| format!("{e:?}"))
}

fn build(source: &str, output: &Path) -> Result<(), String> {
    let verified = prepare(source)?;
    rable_codegen::emit_byte_buffer_elf(&verified, output)
}

fn has_utf8_export(path: &Path) -> bool {
    let bytes = fs::read(path).unwrap();
    let elf = ElfFile64::<cranelift_object::object::Endianness>::parse(&*bytes).unwrap();
    elf.symbols()
        .any(|s| s.name().is_ok_and(|name| name == "rable_buffer_utf8_valid"))
}

const DIRECT: &str = r#"
#[verified]
fn main() -> u8 effects [Alloc]
ensures { result == 255 || result == 0 }
{
    let mut v: Vec<u8> = vec_empty::<u8>();
    let reserved: bool = vec_try_reserve(&mut v, 1048576);
    if reserved {
        let p0: bool = vec_try_push(&mut v, 194);
        let p1: bool = vec_try_push(&mut v, 162);
        let text: String = string_from_verified_utf8(v);
        let byte_count: u64 = string_byte_len(&text);
        let exact: bool = byte_count == 2;
        if exact {
            let second: u8 = string_byte_at(&text, 1);
            let unchanged: bool = second == 162;
            if unchanged {
                let mut bytes: Vec<u8> = string_into_bytes(text);
                let pushed: bool = vec_try_push(&mut bytes, 255);
                if pushed {
                    let last: u8 = vec_at(&bytes, 2);
                    vec_drop(bytes);
                    return last;
                }
                vec_drop(bytes);
                return 99;
            }
        }
        string_drop(text);
        return 99;
    }
    let empty: String = string_from_verified_utf8(v);
    let byte_count: u64 = string_byte_len(&empty);
    string_drop(empty);
    let zero: bool = byte_count == 0;
    if zero { return 0; }
    return 99;
}
"#;

const GUARDED_INPUT: &str = r#"
#[verified]
fn main() -> u8 effects [Alloc, Io]
ensures { result == 1 || result == 2 || result == 3 || result == 4 }
{
    let mut input: u8 = 0;
    let read: u8 = io_read_byte(&mut input);
    let data: bool = read == 0;
    if data {
        let mut v: Vec<u8> = vec_empty::<u8>();
        let reserved: bool = vec_try_reserve(&mut v, 1);
        if reserved {
            let pushed: bool = vec_try_push(&mut v, input);
            if pushed {
                let valid: bool = vec_utf8_valid(&v);
                if valid {
                    let text: String = string_from_verified_utf8(v);
                    let byte: u8 = string_byte_at(&text, 0);
                    let same: bool = byte == input;
                    string_drop(text);
                    if same { return 1; }
                    return 99;
                }
                vec_drop(v);
                return 2;
            }
        }
        vec_drop(v);
        return 3;
    }
    return 4;
}
"#;

const INVALID: &str = r#"
#[verified]
fn main() -> u8 effects [Alloc]
ensures { result == 0 }
{
    let mut v: Vec<u8> = vec_empty::<u8>();
    let reserved: bool = vec_try_reserve(&mut v, 1);
    if reserved {
        let pushed: bool = vec_try_push(&mut v, 255);
        let text: String = string_from_verified_utf8(v);
        string_drop(text);
        return 0;
    }
    vec_drop(v);
    return 0;
}
"#;

#[test]
fn verified_string_retag_erases_to_same_token_without_utf8_runtime() {
    let temporary = tempfile::tempdir().unwrap();
    let output = temporary.path().join("retag");
    build(DIRECT, &output).unwrap();
    // Exact proof-checked UTF-8 conversion needs no native checker/export;
    // reverse conversion then permits a push of a non-UTF-8 byte.
    assert!(!has_utf8_export(&output));
    assert_eq!(Command::new(&output).status().unwrap().code(), Some(255));

    // If allocation fails the exact initialized prefix stays empty, and
    // conversion observes the empty source sentinel without allocating.
    let denied = Command::new("prlimit")
        .args(["--as=524288:524288", "--"])
        .arg(&output)
        .status()
        .unwrap();
    assert_eq!(denied.code(), Some(0));
}

#[test]
fn guard_refines_actual_byte_before_native_string_conversion() {
    let temporary = tempfile::tempdir().unwrap();
    let output = temporary.path().join("guarded");
    build(GUARDED_INPUT, &output).unwrap();
    assert!(has_utf8_export(&output));
    // Native source observes stdin through real runtime I/O. Single
    // ASCII bytes are valid text; standalone continuation and lead
    // bytes are invalid. The verified branch may only convert on true.
    for (input, expected) in [(0, 1), (65, 1), (127, 1), (128, 2), (194, 2), (255, 2)] {
        let mut child = Command::new(&output).stdin(Stdio::piped()).spawn().unwrap();
        child.stdin.take().unwrap().write_all(&[input]).unwrap();
        assert_eq!(child.wait().unwrap().code(), Some(expected));
    }
    assert_eq!(
        Command::new(output)
            .stdin(Stdio::null())
            .status()
            .unwrap()
            .code(),
        Some(4)
    );
}

#[test]
fn invalid_string_prefix_never_gets_executable_artifact() {
    let temporary = tempfile::tempdir().unwrap();
    let output = temporary.path().join("must-not-exist");
    let program = rable_syntax::parse(INVALID).unwrap();
    let (function, allowed) = rable_mir::byte_buffer::lower_source_multi(&program).unwrap();
    // Structurally well-formed does not certify scalar validity.
    assert!(matches!(
        rable_logic::verify_byte_buffer_multi(&function, &allowed),
        Err(rable_logic::ByteBufferError::InvalidUtf8 { .. })
    ));
    assert!(build(INVALID, &output).is_err());
    assert!(!output.exists());
}
