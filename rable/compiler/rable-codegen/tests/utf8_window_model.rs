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
use utf8_oracle::{incomplete_prefixes, oracle};

const SOURCE: &str = include_str!("../../../library/text/utf8_window.rb");
const CASES: [([u8; 4], u64); 48] = [
    ([0, 0xff, 0xff, 0xff], 0),
    ([0; 4], u64::MAX),
    ([65; 4], 5),
    ([0, 0xff, 0xff, 0xff], 1),
    ([0x7f, 0x80, 0xff, 0xff], 4),
    ([0x80, 0, 0, 0], 1),
    ([0xc0, 0x80, 0xff, 0xff], 2),
    ([0xc1, 0xbf, 0xff, 0xff], 2),
    ([0xc2, 0xff, 0xff, 0xff], 1),
    ([0xc2, 0x80, 0xff, 0xff], 2),
    ([0xdf, 0xbf, 0xff, 0xff], 2),
    ([0xdf, 0xc0, 0xff, 0xff], 2),
    ([0xe0, 0, 0, 0], 1),
    ([0xe0, 0x9f, 0xff, 0xff], 2),
    ([0xe0, 0xa0, 0xff, 0xff], 2),
    ([0xe0, 0xa0, 0x80, 0xff], 3),
    ([0xe0, 0xa0, 0x7f, 0xff], 3),
    ([0xe1, 0x80, 0xbf, 0xff], 3),
    ([0xec, 0xbf, 0xbf, 0xff], 4),
    ([0xed, 0xa0, 0xff, 0xff], 2),
    ([0xed, 0x9f, 0xff, 0xff], 2),
    ([0xed, 0x9f, 0xbf, 0xff], 3),
    ([0xed, 0x9f, 0xc0, 0xff], 3),
    ([0xef, 0xbf, 0xbf, 0xff], 4),
    ([0xf0, 0xff, 0xff, 0xff], 1),
    ([0xf0, 0x8f, 0xff, 0xff], 2),
    ([0xf0, 0x90, 0xff, 0xff], 2),
    ([0xf0, 0x90, 0x80, 0xff], 3),
    ([0xf0, 0x90, 0x80, 0x80], 4),
    ([0xf0, 0x90, 0x80, 0x7f], 4),
    ([0xf1, 0x80, 0x80, 0x80], 4),
    ([0xf3, 0xbf, 0xbf, 0xbf], 4),
    ([0xf4, 0x90, 0xff, 0xff], 2),
    ([0xf4, 0x8f, 0xbf, 0xff], 3),
    ([0xf4, 0x8f, 0xbf, 0xbf], 4),
    ([0xf5, 0x80, 0x80, 0x80], 4),
    ([0xf0, 0x9f, 0x92, 0xa9], 1),
    ([0xf0, 0x9f, 0x92, 0xa9], 2),
    ([0xf0, 0x9f, 0x92, 0xa9], 3),
    ([0xf0, 0x9f, 0x92, 0xa9], 4),
    ([0xf0, 0x9f, 0xff, 0xff], 2),
    ([0xf0, 0x9f, 0x92, 0xff], 3),
    ([0xf0, 0x9f, 0x92, 0xff], 4),
    ([0xe2, 0x82, 0xac, 0], 4),
    ([0xe2, 0x82, 0xff, 0xff], 2),
    ([0xe2, 0x82, 0xff, 0xff], 3),
    ([0, 0, 0, 0], 4),
    ([0xff, 0, 0, 0], 4),
];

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
