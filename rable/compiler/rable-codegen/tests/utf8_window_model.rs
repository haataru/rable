#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
//! Four finite, fixed benign closed images; decode, never start them as
//! processes. The independent standard UTF-8 oracle is shared with the
//! much larger pure MIR corpus, not with the Rable implementation.
use rable_logic::{Verdict, verify};
use rable_semantics::{Outcome, Value, compare_model_return, execute, model_linux_elf};
use std::fs;
use std::os::unix::fs::PermissionsExt;
#[path = "../../rable-semantics/tests/support/utf8_window.rs"]
mod utf8_oracle;
use utf8_oracle::{CASES, incomplete_prefixes, oracle, scalar_oracle};

const SOURCE: &str = include_str!("../../../library/text/utf8_window.rb");

#[test]
fn utf8_window_fixed_images_match_exact_packed_scalar_observations_without_launch() {
    let prefixes = incomplete_prefixes();
    let scratch = tempfile::tempdir().unwrap();
    // Exactly 12 independently expected 5-bit cells per closed image;
    // each status/width is uniquely recoverable from the full u64 return.
    for (group, cases) in CASES.chunks(12).enumerate() {
        let mut expected = 0u64;
        let mut body = String::from("let mut packed:u64 = 0;");
        let mut cells = Vec::new();
        for (i, &(bytes, used)) in cases.iter().enumerate() {
            let (width, status) = oracle(bytes, used, &prefixes);
            let cell = u64::from(status) * 5 + width;
            cells.push(cell);
            expected = expected.checked_mul(32).unwrap() + cell;
            let [a, b, c, d] = bytes;
            body.push_str(&format!("let w{i}:Utf8Boundary = utf8_window_boundary([{a},{b},{c},{d}],{used}); packed = packed*32 + cast::<u64>(w{i}.status)*5 + w{i}.width;"));
        }
        let source = format!(
            "{SOURCE}\n#[verified] #[total] fn main()->u64 ensures{{result=={expected}}} {{{body}return packed;}}"
        );
        let p = rable_mir::lower(&rable_syntax::parse(&source).unwrap()).unwrap();
        let proved = verify(&p);
        assert!(
            proved.findings.iter().all(|f| f.verdict == Verdict::Proved),
            "{:?}",
            proved.findings
        );
        let token = proved.verified.unwrap();
        assert_eq!(token.program(), &p);
        let mir = execute(&p, "main", &[], 100_000);
        assert_eq!(mir, Outcome::Returned(Value::U64(expected)));
        let image = scratch.path().join(format!("window-{group}"));
        rable_codegen::emit_elf(&token, &image).unwrap();
        fs::set_permissions(&image, fs::Permissions::from_mode(0o400)).unwrap();
        let bytes = fs::read(&image).unwrap();
        assert!(bytes.starts_with(b"\x7fELF") && bytes.len() < 16 * 1024 * 1024);
        let decoded = model_linux_elf(&bytes, 100_000).unwrap();
        compare_model_return(&mir, &decoded).unwrap();
        assert_eq!(decoded.exit_arg, expected);
        // Compare every actual observed result cell, not a checksum.
        for (i, &wanted) in cells.iter().rev().enumerate() {
            assert_eq!(
                (decoded.exit_arg >> (i * 5)) & 31,
                wanted,
                "group={group},reverse-cell={i}"
            );
        }
    }
}

#[test]
fn utf8_scalar_window_fixed_decoded_images_match_all_packed_cells_without_launch() {
    let prefixes = incomplete_prefixes();
    let scratch = tempfile::tempdir().unwrap();
    // Two exact 26-bit cells per image. Reuse 12 representative entries
    // of the shared 48-case window corpus (full corpus is checked in MIR).
    // No checksum, generated host process, or additional framing algorithm.
    let chosen = [0, 1, 3, 4, 8, 9, 15, 20, 21, 29, 34, 35];
    const BASE: u64 = 1 << 26;
    const SCALAR_BASE: u64 = 1 << 21;
    for (group, indices) in chosen.chunks(2).enumerate() {
        let mut expected = 0u64;
        let mut body = String::from("let mut packed:u64 = 0;");
        let mut cells = Vec::new();
        for (i, &index) in indices.iter().enumerate() {
            let (bytes, used) = CASES[index];
            let (width, status, scalar) = scalar_oracle(bytes, used, &prefixes);
            let cell = (u64::from(status) * 5 + width) * SCALAR_BASE + scalar;
            assert!(cell < BASE);
            cells.push(cell);
            expected = expected.checked_mul(BASE).unwrap() + cell;
            let [a, b, c, d] = bytes;
            body.push_str(&format!("let w{i}:Utf8Scalar = utf8_window_decode([{a},{b},{c},{d}],{used}); packed = packed*{BASE} + (cast::<u64>(w{i}.status)*5 + w{i}.width)*{SCALAR_BASE} + w{i}.value;"));
        }
        let source = format!(
            "{SOURCE}\n#[verified] #[total] fn main()->u64 ensures{{result=={expected}}} {{{body}return packed;}}"
        );
        let p = rable_mir::lower(&rable_syntax::parse(&source).unwrap()).unwrap();
        let proved = verify(&p);
        assert!(
            proved.findings.iter().all(|f| f.verdict == Verdict::Proved),
            "{:?}",
            proved.findings
        );
        let token = proved.verified.unwrap();
        assert_eq!(token.program(), &p);
        let mir = execute(&p, "main", &[], 100_000);
        assert_eq!(mir, Outcome::Returned(Value::U64(expected)));
        let image = scratch.path().join(format!("scalar-window-{group}"));
        rable_codegen::emit_elf(&token, &image).unwrap();
        fs::set_permissions(&image, fs::Permissions::from_mode(0o400)).unwrap();
        let bytes = fs::read(&image).unwrap();
        assert!(bytes.starts_with(b"\x7fELF") && bytes.len() < 16 * 1024 * 1024);
        let decoded = model_linux_elf(&bytes, 100_000).unwrap();
        compare_model_return(&mir, &decoded).unwrap();
        assert_eq!(decoded.exit_arg, expected);
        for (i, &wanted) in cells.iter().rev().enumerate() {
            let actual = (decoded.exit_arg >> (i * 26)) & (BASE - 1);
            assert_eq!(actual, wanted, "group={group},reverse-cell={i}");
            assert_eq!(actual & (SCALAR_BASE - 1), wanted & (SCALAR_BASE - 1));
        }
    }
}
