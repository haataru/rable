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

const INPUT: &str = r#"
#[verified]
fn main() -> u8 effects [Alloc, Io]
ensures { result == 1 || result == 2 || result == 3 || result == 4 || result == 5 }
{
    let mut input: u8 = 0;
    let read: u8 = io_read_byte(&mut input);
    let data: bool = read == 0;
    if data {
        let mut v: Vec<u8> = vec_empty::<u8>();
        let reserved: bool = vec_try_reserve(&mut v, 1048576);
        if reserved {
            let pushed: bool = vec_try_push(&mut v, input);
            if pushed {
                let converted:Result<String,Vec<u8>>=string_try_from_utf8(v);
                match converted {
                    Result::<String,Vec<u8>>::Ok(text) => {
                        let length: u64 = string_byte_len(&text);
                        let exact: bool = length == 1;
                        if exact {
                            let byte: u8 = string_byte_at(&text, 0);
                            let same: bool = byte == input;
                            string_drop(text);
                            if same { return 1; }
                            return 99;
                        }
                        string_drop(text);
                        return 99;
                    },
                    Result::<String,Vec<u8>>::Err(bytes) => {
                        let length: u64 = vec_len(&bytes);
                        let exact: bool = length == 1;
                        if exact {
                            let byte: u8 = vec_at(&bytes, 0);
                            let same: bool = byte == input;
                            vec_drop(bytes);
                            if same { return 2; }
                            return 99;
                        }
                        vec_drop(bytes);
                        return 99;
                    }
                }
            }
        }
        let empty:Result<String,Vec<u8>>=string_try_from_utf8(v);
        match empty {
            Result::<String,Vec<u8>>::Ok(text) => {
                let length: u64 = string_byte_len(&text);
                string_drop(text);
                let zero: bool = length == 0;
                if zero { return 3; }
                return 99;
            },
            Result::<String,Vec<u8>>::Err(bytes) => {
                vec_drop(bytes);
                return 99;
            }
        }
    }
    let eof: bool = read == 1;
    if eof { return 4; }
    return 5;
}
"#;

const EMPTY: &str = r#"
#[verified]
fn main() -> u8 effects [Alloc]
ensures { result == 0 }
{
    let mut v: Vec<u8> = vec_empty::<u8>();
    let reserved: bool = vec_try_reserve(&mut v, 1048576);
    let converted:Result<String,Vec<u8>>=string_try_from_utf8(v);
    match converted {
        Result::<String,Vec<u8>>::Ok(text) => {
            let length: u64 = string_byte_len(&text);
            string_drop(text);
            let zero: bool = length == 0;
            if zero { return 0; }
            return 99;
        },
        Result::<String,Vec<u8>>::Err(bytes) => {
            vec_drop(bytes);
            return 99;
        }
    }
}
"#;

#[test]
fn consuming_result_moves_exact_payload_for_all_stdin_bytes() {
    let temp = tempfile::tempdir().unwrap();
    let output = temp.path().join("input");
    build(INPUT, &output).unwrap();
    // Only the terminator asks for the UTF-8 ABI; no explicit query exists
    // in the source.
    assert!(has_utf8_export(&output));

    for byte in 0u8..=255 {
        let mut child = Command::new(&output).stdin(Stdio::piped()).spawn().unwrap();
        child.stdin.take().unwrap().write_all(&[byte]).unwrap();
        let expected = if std::str::from_utf8(&[byte]).is_ok() {
            1
        } else {
            2
        };
        assert_eq!(child.wait().unwrap().code(), Some(expected), "byte {byte}");
    }
    assert_eq!(
        Command::new(&output)
            .stdin(Stdio::null())
            .status()
            .unwrap()
            .code(),
        Some(4),
    );
    // Linux permits opening a directory for reading, but read(2) on that
    // descriptor fails with EISDIR. This is a regular host I/O error.
    let directory = fs::File::open(temp.path()).unwrap();
    assert_eq!(
        Command::new(&output)
            .stdin(Stdio::from(directory))
            .status()
            .unwrap()
            .code(),
        Some(5),
    );

    let mut denied = Command::new("prlimit")
        .args(["--as=524288:524288", "--"])
        .arg(&output)
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    denied.stdin.take().unwrap().write_all(&[255]).unwrap();
    assert_eq!(denied.wait().unwrap().code(), Some(3));
}

#[test]
fn empty_and_allocation_denied_payload_are_both_valid_text() {
    let temp = tempfile::tempdir().unwrap();
    let output = temp.path().join("empty");
    build(EMPTY, &output).unwrap();
    assert!(has_utf8_export(&output));
    assert_eq!(Command::new(&output).status().unwrap().code(), Some(0));
    assert_eq!(
        Command::new("prlimit")
            .args(["--as=524288:524288", "--"])
            .arg(output)
            .status()
            .unwrap()
            .code(),
        Some(0),
    );
}

#[test]
fn wrong_variant_postcondition_and_consumed_owner_have_no_artifact() {
    let temp = tempfile::tempdir().unwrap();
    let output = temp.path().join("reject");
    let wrong = INPUT.replace("result == 2 || ", "");
    assert!(build(&wrong, &output).is_err());
    assert!(!output.exists());
    let consumed = EMPTY.replace(
        "let length: u64 = string_byte_len(&text);",
        "let length: u64 = vec_len(&v);",
    );
    assert!(build(&consumed, &output).is_err());
    assert!(!output.exists());
}
