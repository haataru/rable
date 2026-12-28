use rable_mir::pure_file_fold::PathImageModuleSource;

const ROOT: &str = r#"
mod outcome; mod mini_ast; mod mini_lexer; mod mini_compile; mod mini_elf; mod mini_native;
use crate::mini_compile::Program;
use crate::mini_compile::compile as compile_source;
use crate::mini_elf::ImageWord;
use crate::mini_elf::pack as pack_source;
use crate::mini_elf::emit_word as emit_source;
#[verified] #[total]
fn compile(src:[u64;8],used:u64)->Program
    ensures {result.used<=32 && result.error<=7}
    ensures {(result.error==6)==(used>64)}
    ensures {result.error==0 || result.used==0}
{return compile_source(src,used);}
#[verified] #[total]
fn pack(words:[u16;16])->[u64;4] {return pack_source(words);}
#[verified] #[total]
fn emit_word(code:[u64;4],used:u64,index:u64)->ImageWord
    ensures {result.total<=312}
    ensures {result.error==0 || (result.total==0 && result.bits==0)}
    ensures {index<(result.total>>3) || result.bits==0}
{return emit_source(code,used,index);}
"#;

pub(crate) fn modules() -> Vec<PathImageModuleSource> {
    let files = [
        ("", ROOT),
        ("outcome", include_str!("../../../../library/outcome.rb")),
        ("mini_ast", include_str!("../../../../library/mini_ast.rb")),
        (
            "mini_lexer",
            include_str!("../../../../library/mini_lexer.rb"),
        ),
        (
            "mini_compile",
            include_str!("../../../../library/mini_compile.rb"),
        ),
        ("mini_elf", include_str!("../../../../library/mini_elf.rb")),
        (
            "mini_native",
            include_str!("../../../../library/mini_native.rb"),
        ),
    ];
    files
        .into_iter()
        .map(|(name, source)| PathImageModuleSource {
            path: if name.is_empty() {
                vec![]
            } else {
                vec![name.into()]
            },
            source: source.to_owned(),
        })
        .collect()
}
