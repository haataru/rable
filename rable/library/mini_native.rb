// Ordinary composition of the actual runtime mini frontend and original
// target emitter. This library performs neither file I/O nor host execution.
use crate::mini_compile::Program;
use crate::mini_compile::compile;
use crate::mini_elf::ImageWord;
use crate::mini_elf::pack;
use crate::mini_elf::emit_word;

// The two diagnostic namespaces are deliberately distinct. A prepared
// value is data, not a proof/admission token; a caller can construct one.
pub const BAD_PREPARED:u8=6;
pub struct PreparedElf {code:[u64;4],used:u64,total:u64,source_error:u8,target_error:u8}
pub struct OutputWord {bits:u64,total:u64,source_error:u8,target_error:u8}

#[verified]
#[total]
fn failed_source(error:u8)->PreparedElf
    requires {error>0 && error<=7}
    ensures {result.source_error==error && result.target_error==0 && result.total==0 && result.used==0}
    ensures {forall k:u64 in 0..4 {result.code[k]==0}}
{
    return new PreparedElf{code:[0,0,0,0],used:0,total:0,source_error:error,target_error:0};
}

#[verified]
#[total]
fn failed_target(error:u8)->PreparedElf
    requires {error>0 && error<=5}
    ensures {result.source_error==0 && result.target_error==error && result.total==0 && result.used==0}
    ensures {forall k:u64 in 0..4 {result.code[k]==0}}
{
    return new PreparedElf{code:[0,0,0,0],used:0,total:0,source_error:0,target_error:error};
}

// The source compiler runs exactly once in this function. Accessors
// consume the resulting value (Copy data) rather than the original source.
#[verified]
#[total]
pub fn prepare_source(src:[u64;8],used:u64)->PreparedElf
    ensures {result.source_error<=7 && result.target_error<=5}
    ensures {result.source_error==0 || result.target_error==0}
    ensures {(result.source_error==6)==(used>64)}
    ensures {result.source_error!=0 || result.target_error!=0 || (result.total>=200 && result.total<=312 && result.used>=4 && result.used<=32 && result.total==184+result.used*4)}
    ensures {(result.source_error==0 && result.target_error==0) || (result.total==0 && result.used==0)}
    ensures {forall k:u64 in 0..4 { (result.source_error==0 && result.target_error==0) || result.code[k]==0 }}
{
    let program:Program=compile(src,used);
    if program.error!=0 {return failed_source(program.error);}
    let code:[u64;4]=pack(program.words);
    let initial:ImageWord=emit_word(code,program.used,0);
    if initial.error!=0 {return failed_target(initial.error);}
    return new PreparedElf{code,used:program.used,total:initial.total,source_error:0,target_error:0};
}

#[verified]
#[total]
fn bad_prepared()->OutputWord
    ensures {result.bits==0 && result.total==0 && result.source_error==0 && result.target_error==BAD_PREPARED}
{
    return new OutputWord{bits:0,total:0,source_error:0,target_error:BAD_PREPARED};
}

// Revalidate the actual packed bytecode and exact advertised size. No
// inactive output, inconsistent metadata or failure can expose any bits,
// even when callers fabricate a nominal PreparedElf value. This does not
// guarantee arbitrary values came from the frontend.
#[verified]
#[total]
pub fn word_at(p:PreparedElf,index:u64)->OutputWord
    ensures {result.source_error<=7 && result.target_error<=BAD_PREPARED}
    ensures {result.source_error==0 || result.target_error==0}
    ensures {(result.source_error==0 && result.target_error==0) || (result.total==0 && result.bits==0)}
    ensures {result.source_error!=0 || result.target_error!=0 || (result.total>=200 && result.total<=312 && result.total==p.total)}
    ensures {result.source_error!=0 || result.target_error!=0 || index<(result.total>>3) || result.bits==0}
{
    if p.source_error>7 || p.target_error>5 || (p.source_error!=0 && p.target_error!=0) {return bad_prepared();}
    if p.source_error!=0 {return new OutputWord{bits:0,total:0,source_error:p.source_error,target_error:0};}
    if p.target_error!=0 {return new OutputWord{bits:0,total:0,source_error:0,target_error:p.target_error};}
    let word:ImageWord=emit_word(p.code,p.used,index);
    if word.error!=0 {return new OutputWord{bits:0,total:0,source_error:0,target_error:word.error};}
    if word.total!=p.total {return bad_prepared();}
    return new OutputWord{bits:word.bits,total:word.total,source_error:0,target_error:0};
}
