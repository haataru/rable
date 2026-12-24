#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use cranelift_object::object::{Object, ObjectSymbol, read::elf::ElfFile64};
use std::{fs, path::Path, process::Command};

fn build(source: &str, output: &Path) {
    let program = rable_syntax::parse(source).unwrap();
    let (function, allowed) = rable_mir::byte_buffer::lower_source_multi(&program).unwrap();
    let verified = rable_logic::verify_byte_buffer_multi(&function, &allowed).unwrap();
    rable_codegen::emit_byte_buffer_elf(&verified, output).unwrap();
}

fn source_for(bytes: &[u8], success: u8) -> String {
    let mut pushes = String::new();
    for (i, byte) in bytes.iter().enumerate() {
        pushes.push_str(&format!("let p{i}: bool = vec_try_push(&mut v, {byte});\n"));
    }
    // Require sentinel validity both before any allocation and on actual
    // denial. If allocation succeeds, require a valid positive-capacity
    // empty owner; then inspect the complete initialized prefix.
    format!(
        r#"
#[verified]
fn main() -> u8 effects [Alloc]
ensures {{ result == {success} || result == 2 }}
{{
    let mut v: Vec<u8> = vec_empty::<u8>();
    let sentinel: bool = vec_utf8_valid(&v);
    if sentinel {{
        let reserved: bool = vec_try_reserve(&mut v, 1048576);
        if reserved {{
            let allocated_empty: bool = vec_utf8_valid(&v);
            if allocated_empty {{
                {pushes}
                let length: u64 = vec_len(&v);
                let exact: bool = length == {length};
                if exact {{
                    let valid: bool = vec_utf8_valid(&v);
                    vec_drop(v);
                    if valid {{ return 1; }}
                    return 0;
                }}
            }}
            vec_drop(v);
            return 99;
        }}
        let denied_empty: bool = vec_utf8_valid(&v);
        vec_drop(v);
        if denied_empty {{ return 2; }}
        return 99;
    }}
    vec_drop(v);
    return 99;
}}
"#,
        length = bytes.len()
    )
}

fn has_utf8_export(path: &Path) -> bool {
    let bytes = fs::read(path).unwrap();
    let elf = ElfFile64::<cranelift_object::object::Endianness>::parse(&*bytes).unwrap();
    elf.symbols()
        .any(|s| s.name().is_ok_and(|name| name == "rable_buffer_utf8_valid"))
}

#[test]
fn initialized_prefix_utf8_matches_admitted_source_on_actual_native_paths() {
    let temporary = tempfile::tempdir().unwrap();
    for (i, (bytes, valid)) in [
        (&[][..], 1),
        (&[0x00, 0x7f, 0xc2, 0xa2][..], 1),
        (&[0xf0, 0x9f, 0x92, 0xa9][..], 1),
        (&[0xf0, 0x9f][..], 0),
        (&[0xc0, 0x80][..], 0),
        (&[0xed, 0xa0, 0x80][..], 0),
    ]
    .into_iter()
    .enumerate()
    {
        let output = temporary.path().join(format!("utf8-{i}"));
        build(&source_for(bytes, valid), &output);
        assert!(has_utf8_export(&output));
        assert_eq!(
            Command::new(&output).status().unwrap().code(),
            Some(valid as i32),
            "prefix {bytes:?}",
        );
        let denied = Command::new("prlimit")
            .args(["--as=524288:524288", "--"])
            .arg(&output)
            .status()
            .unwrap();
        assert_eq!(denied.code(), Some(2), "denied prefix {bytes:?}");
    }
}

#[test]
fn ordinary_heap_source_keeps_eight_export_runtime() {
    let source = include_str!("../../rable-mir/tests/fixtures/byte-buffer/four-owners.rb");
    let temporary = tempfile::tempdir().unwrap();
    let output = temporary.path().join("old-heap");
    build(source, &output);
    assert!(!has_utf8_export(&output));
    assert_eq!(Command::new(output).status().unwrap().code(), Some(11));
}
