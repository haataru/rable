#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
//! Fixed closed model-only ELF tests for the ordinary borrowed slice cursor.
//! Every Some value + next offset is encoded injectively; zero denotes None.
//! The generated application is never started.
use rable_logic::{Verdict, verify};
use rable_mir::{Program, RawModuleUnit, lower, resolve_project_modules};
use rable_semantics::{Outcome, Value, compare_model_return, execute, model_linux_elf};
use rable_syntax::parse_project_module;
use std::{fs, os::unix::fs::PermissionsExt, path::Path};
const CURSOR: &str = include_str!("../../../library/slice_cursor.rb");
const OUTCOME: &str = include_str!("../../../library/outcome.rb");
const EXAMPLE: &str = include_str!("../../../library/slice_cursor_example.rb");
const HEADER: &str = "mod outcome; mod slice_cursor; use crate::outcome::Option; use crate::slice_cursor::SliceItem; use crate::slice_cursor::next;";
const BASE: u64 = 1 << 23;
fn program(root: &str, cursor: &str) -> Program {
    let units = vec![
        RawModuleUnit {
            path: vec![],
            offset: 0,
            file: parse_project_module(root).unwrap(),
        },
        RawModuleUnit {
            path: vec!["outcome".into()],
            offset: 100_000,
            file: parse_project_module(OUTCOME).unwrap(),
        },
        RawModuleUnit {
            path: vec!["slice_cursor".into()],
            offset: 200_000,
            file: parse_project_module(cursor).unwrap(),
        },
    ];
    lower(&resolve_project_modules(units).unwrap()).unwrap()
}
fn decode(root: &str, path: &Path, expected: u64) -> u64 {
    let p = program(root, CURSOR);
    let checked = verify(&p);
    assert!(
        checked
            .findings
            .iter()
            .all(|f| f.verdict == Verdict::Proved),
        "{:?}",
        checked
            .findings
            .iter()
            .filter(|f| f.verdict != Verdict::Proved)
            .collect::<Vec<_>>()
    );
    let proof = checked.verified.unwrap();
    assert_eq!(proof.program(), &p);
    let mir = execute(&p, "main", &[], 100_000);
    assert_eq!(mir, Outcome::Returned(Value::U64(expected)));
    rable_codegen::emit_elf(&proof, path).unwrap();
    fs::set_permissions(path, fs::Permissions::from_mode(0o400)).unwrap();
    let bytes = fs::read(path).unwrap();
    assert!(bytes.starts_with(b"\x7fELF") && bytes.len() < 16 * 1024 * 1024);
    let observed = model_linux_elf(&bytes, 100_000).unwrap();
    compare_model_return(&mir, &observed).unwrap();
    assert_eq!(observed.exit_arg, expected);
    assert_eq!(fs::read(path).unwrap(), bytes);
    assert_eq!(
        fs::symlink_metadata(path).unwrap().permissions().mode() & 0o7777,
        0o400
    );
    observed.exit_arg
}
#[test]
fn borrowed_cursor_model_matches_fixed_source_windows_and_exact_packed_values_without_launch() {
    use std::fmt::Write as _;
    // Distinct backing sentinels, signed extremes, empty view at its end,
    // out-of-range and maximum offsets, and maximum admitted extent.
    let backing = [71i16, i16::MIN, -9, 42, i16::MAX, 93];
    let wide = (0..64)
        .map(|i| if i == 63 { i16::MIN } else { i })
        .collect::<Vec<i16>>();
    let cases: [(&[i16], usize, usize, u64); 8] = [
        (&backing, 1, 5, 0),
        (&backing, 1, 5, 1),
        (&backing, 1, 5, 2),
        (&backing, 1, 5, 3),
        (&backing, 1, 5, 4),
        (&backing, 6, 6, 0),
        (&backing, 1, 5, u64::MAX),
        (&wide, 0, 64, 63),
    ];
    let dir = tempfile::tempdir().unwrap();
    for (group, rows) in cases.chunks(2).enumerate() {
        let mut body = String::from("let mut packed:u64=0;");
        let mut exact = 0u64;
        let mut cells = Vec::new();
        for (i, (data, lo, hi, pos)) in rows.iter().enumerate() {
            // Rust's get is independent of the Rable implementation.
            let item = usize::try_from(*pos)
                .ok()
                .and_then(|i| data[*lo..*hi].get(i));
            let expected = item.map_or(0, |v| 1 + (i64::from(*v) + 32768) as u64 * 128 + pos + 1);
            assert!(expected < BASE);
            cells.push(expected);
            exact = exact * BASE + expected;
            let array = data
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(",");
            write!(&mut body,"let d{i}:[i16;{}]=[{array}];let r{i}=next::<i16>(&d{i}[{lo}..{hi}],{pos});let mut c{i}:u64=0;if is_variant(r{i},Option::<SliceItem<i16>>::Some){{let v{i}=payload(r{i},Option::<SliceItem<i16>>::Some,0);c{i}=1+cast::<u64>(cast::<i64>(v{i}.value)+32768)*128+v{i}.next;}}packed=packed*{BASE}+c{i};",data.len()).unwrap();
        }
        let root = format!(
            "{HEADER}\n#[verified] #[total] fn main()->u64 ensures{{result=={exact}}}{{{body}return packed;}}"
        );
        let actual = decode(&root, &dir.path().join(format!("slice-{group}")), exact);
        assert_eq!([actual / BASE, actual % BASE], [cells[0], cells[1]]);
    }
    assert_eq!(decode(EXAMPLE, &dir.path().join("client"), 42), 42);
}
#[test]
fn borrowed_cursor_false_progress_refuses_verification_before_any_elf() {
    let changed = CURSOR.replace(".next == position + 1", ".next == position");
    assert_ne!(changed, CURSOR);
    let p = program(EXAMPLE, &changed);
    let rejected = verify(&p);
    assert!(rejected.verified.is_none());
    assert!(
        rejected
            .findings
            .iter()
            .any(|f| f.verdict == Verdict::Refuted)
    );
}
