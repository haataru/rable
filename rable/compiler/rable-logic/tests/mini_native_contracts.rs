//! Ordinary module composition proof for the actual runtime source compiler
//! and original mini target emitter. This does not admit native execution.
use rable_logic::{Verdict, verify};
use rable_mir::{RawModuleUnit, decode_program, encode_program, lower, resolve_project_modules};
use rable_syntax::parse_project_module;

#[test]
fn runtime_source_to_elf_module_contracts_are_admitted() {
    let root = r#"
mod outcome; mod mini_ast; mod mini_lexer; mod mini_compile; mod mini_elf; mod mini_native;
use crate::mini_native::PreparedElf;
use crate::mini_native::OutputWord;
use crate::mini_native::prepare_source;
use crate::mini_native::word_at;
#[verified] #[total]
fn prepare(src:[u64;8],used:u64)->PreparedElf
    ensures {result.source_error<=7 && result.target_error<=5}
    ensures {(result.source_error==6)==(used>64)}
    ensures {(result.source_error==0 && result.target_error==0) || (result.total==0 && result.used==0)}
{return prepare_source(src,used);}
#[verified] #[total]
fn output(p:PreparedElf,index:u64)->OutputWord
    ensures {result.source_error<=7 && result.target_error<=6}
    ensures {(result.source_error==0 && result.target_error==0) || (result.total==0 && result.bits==0)}
    ensures {result.source_error!=0 || result.target_error!=0 || index<(result.total>>3) || result.bits==0}
{return word_at(p,index);}
"#;
    let units = [
        ("", root),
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
    .map(|(i, (name, source))| RawModuleUnit {
        path: if name.is_empty() {
            vec![]
        } else {
            vec![name.into()]
        },
        file: parse_project_module(source).unwrap_or_else(|e| panic!("{name}: {e:?}")),
        offset: i * 100_000,
    })
    .collect();
    let mir = lower(&resolve_project_modules(units).unwrap()).unwrap();
    let replay = decode_program(&encode_program(&mir).unwrap()).unwrap();
    assert_eq!(mir, replay);
    let checked = verify(&replay);
    let failures = checked
        .findings
        .iter()
        .filter(|f| f.verdict != Verdict::Proved)
        .collect::<Vec<_>>();
    assert!(checked.verified.is_some(), "{failures:?}");
    assert!(failures.is_empty(), "{failures:?}");
}
