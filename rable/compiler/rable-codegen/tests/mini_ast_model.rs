#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
//! Ordinary fixed AST arena client through proof, MIR and decoded x86; no host.
use rable_logic::{Verdict, verify};
use rable_mir::{RawModuleUnit, lower, resolve_project_modules};
use rable_semantics::{Outcome, Value, compare_model_return, execute, model_linux_elf};
use rable_syntax::parse_project_module;
use std::{fs, os::unix::fs::PermissionsExt};
#[test]
fn actual_ordinary_ast_arena_client_matches_machine_without_launch() {
    let units = [
        ("", include_str!("../../../library/mini_ast_example.rb")),
        ("outcome", include_str!("../../../library/outcome.rb")),
        ("mini_ast", include_str!("../../../library/mini_ast.rb")),
    ]
    .into_iter()
    .enumerate()
    .map(|(i, (name, source))| RawModuleUnit {
        path: if name.is_empty() {
            vec![]
        } else {
            vec![name.into()]
        },
        offset: i * 100_000,
        file: parse_project_module(source).unwrap(),
    })
    .collect();
    let p = lower(&resolve_project_modules(units).unwrap()).unwrap();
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
    let mir = execute(&p, "main", &[], 100_000);
    assert_eq!(mir, Outcome::Returned(Value::U64(42)));
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("ast-model-only");
    rable_codegen::emit_elf(&proof, &path).unwrap();
    fs::set_permissions(&path, fs::Permissions::from_mode(0o400)).unwrap();
    let bytes = fs::read(&path).unwrap();
    let observed = model_linux_elf(&bytes, 100_000).unwrap();
    compare_model_return(&mir, &observed).unwrap();
    assert_eq!(observed.exit_arg, 42);
    assert_eq!(fs::read(&path).unwrap(), bytes);
}
