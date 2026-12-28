//! Contracts of the actual bounded Rable ELF emitter, not a Rust substitute.
use rable_logic::{Verdict, verify};
use rable_mir::{RawModuleUnit, decode_program, encode_program, lower, resolve_project_modules};
use rable_syntax::parse_project_module;

#[test]
fn runtime_mini_elf_contracts_are_admitted() {
    let root = r#"
mod mini_elf;
use crate::mini_elf::ImageWord;
use crate::mini_elf::emit_word;
#[verified] #[total]
fn run(code:[u64;4],used:u64,index:u64)->ImageWord
    ensures {result.error<=5}
    ensures {result.error!=0 || (result.total>=200 && result.total<=312 && (result.total & 7)==0)}
    ensures {result.error==0 || (result.total==0 && result.bits==0)}
    ensures {result.error!=0 || index<(result.total>>3) || result.bits==0}
{return emit_word(code,used,index);}
"#;
    let units = [
        ("", root),
        ("mini_elf", include_str!("../../../library/mini_elf.rb")),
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
