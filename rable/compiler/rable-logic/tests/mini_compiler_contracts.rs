//! Verify actual compiler implementation contracts; no generated ELF launch.
use rable_logic::{Verdict, verify};
use rable_mir::{RawModuleUnit, decode_program, encode_program, lower, resolve_project_modules};
use rable_syntax::parse_project_module;

#[test]
fn runtime_mini_compiler_contracts_are_admitted() {
    let root = r#"
mod outcome; mod mini_ast; mod mini_lexer; mod mini_compile;
use crate::mini_compile::Program;
use crate::mini_compile::compile;
#[verified] #[total] fn run(src:[u64;8],used:u64)->Program
    ensures { result.used<=32 && (result.used&1)==0 }
    ensures { (result.error==6)==(used>64) }
    ensures { result.error==0 || result.used==0 }
    ensures { forall k:u64 in 0..16 { k<(result.used>>1) || result.words[k]==0 } }
{return compile(src,used);}
"#;
    let files = [
        ("", root),
        ("outcome", include_str!("../../../library/outcome.rb")),
        ("mini_ast", include_str!("../../../library/mini_ast.rb")),
        ("mini_lexer", include_str!("../../../library/mini_lexer.rb")),
        (
            "mini_compile",
            include_str!("../../../library/mini_compile.rb"),
        ),
    ];
    let units = files
        .into_iter()
        .enumerate()
        .map(|(i, (name, source))| RawModuleUnit {
            path: if name.is_empty() {
                vec![]
            } else {
                vec![name.into()]
            },
            offset: i * 100_000,
            file: parse_project_module(source).unwrap_or_else(|e| panic!("{name}: {e:?}")),
        })
        .collect();
    let mir = lower(&resolve_project_modules(units).unwrap()).unwrap();
    let replay = decode_program(&encode_program(&mir).unwrap()).unwrap();
    assert_eq!(mir, replay);
    let checked = verify(&replay);
    assert!(
        checked.verified.is_some(),
        "{:?}",
        checked
            .findings
            .iter()
            .filter(|f| f.verdict != Verdict::Proved)
            .collect::<Vec<_>>()
    );
    assert!(
        checked
            .findings
            .iter()
            .all(|f| f.verdict == Verdict::Proved)
    );
}
