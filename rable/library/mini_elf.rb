// Original bounded mini-language target lowering. No host dependency,
// linker, file access or execution. Eight bytes per instruction;
// actual arithmetic executes only in the emitted program.
pub const BAD_LENGTH:u8=1;
pub const BAD_OPCODE:u8=2;
pub const BAD_STACK:u8=3;
pub const BAD_LOCAL:u8=4;
pub const BAD_HALT:u8=5;
pub struct ImageWord {bits:u64, total:u64, error:u8}

// Compact 16 little-endian u16 instructions into four u64 words.
#[verified]
#[total]
fn pack4(a:u16,b:u16,c:u16,d:u16)->u64
    ensures {result==(cast::<u64>(a) | (cast::<u64>(b)<<16) | (cast::<u64>(c)<<32) | (cast::<u64>(d)<<48))}
{
    return cast::<u64>(a) | (cast::<u64>(b)<<16) | (cast::<u64>(c)<<32) | (cast::<u64>(d)<<48);
}

#[verified]
#[total]
pub fn pack(words:[u16;16])->[u64;4] {
    return [pack4(words[0],words[1],words[2],words[3]),
            pack4(words[4],words[5],words[6],words[7]),
            pack4(words[8],words[9],words[10],words[11]),
            pack4(words[12],words[13],words[14],words[15])];
}

#[verified]
#[total]
fn instruction(code:[u64;4],i:u64)->u16
    requires {i<16}
    ensures {result==cast::<u16>((code[i/4] >> ((i%4)*16))%65536)}
{
    return cast::<u16>((code[i/4] >> ((i%4)*16))%65536);
}

// Accept only closed postfix programs with single-assignment local slots,
// exactly one final HALT, and initialized stack operands. No arithmetic
// on source data, and no bytes from the inactive suffix are consulted.
#[verified]
#[total]
pub fn validate(code:[u64;4],used:u64)->u8
    ensures {result<=BAD_HALT}
    ensures {(result==BAD_LENGTH)==(used<4 || used>32 || used%2!=0)}
{
    if used<4 || used>32 || used%2!=0 {return BAD_LENGTH;}
    let n:u64=used/2;
    let mut i:u64=0;
    let mut depth:u64=0;
    let mut local:[bool;4]=[false,false,false,false];
    while i<n
        invariant {i<=n && n<=16 && depth<=16}
        decreases {n-i}
    {
        let w:u16=instruction(code,i);
        let op:u8=cast::<u8>(w%256);
        let arg:u64=cast::<u64>(w/256);
        if op==1 || op==2 {
            if op==2 {
                if arg>=4 {return BAD_LOCAL;}
                if !local[arg] {return BAD_LOCAL;}
            }
            if depth==16 {return BAD_STACK;}
            depth=depth+1;
        } else {
            if op==3 || op==4 || op==5 {
                if arg!=0 {return BAD_OPCODE;}
                if depth<2 {return BAD_STACK;}
                depth=depth-1;
            } else {
                if op==6 {
                    if arg>=4 {return BAD_LOCAL;}
                    if local[arg] {return BAD_LOCAL;}
                    if depth!=1 {return BAD_STACK;}
                    local[arg]=true;
                    depth=0;
                } else {
                    if op==7 {
                        if arg!=0 {return BAD_OPCODE;}
                        if i+1!=n {return BAD_HALT;}
                        if depth!=1 {return BAD_STACK;}
                        return 0;
                    } else {return BAD_OPCODE;}
                }
            }
        }
        i=i+1;
    }
    return BAD_HALT;
}

// ELF64 ET_EXEC, single RX PT_LOAD and explicit non-executable RW
// GNU_STACK. No sections, imports, relocations or other program headers.
#[verified]
#[total]
fn header(i:u64,total:u64)->u64
    requires {i<22 && total<=312}
{
    if i==0 {return 0x00010102464c457f;}
    if i==2 {return 0x00000001003e0002;}
    if i==3 {return 0x4000b0;}
    if i==4 {return 64;}
    if i==6 {return 0x0038004000000000;}
    if i==7 {return 2;}
    if i==8 {return 0x0000000500000001;}
    if i==10 || i==11 {return 0x400000;}
    if i==12 || i==13 {return total;}
    if i==14 {return 4096;}
    if i==15 {return 0x000000066474e551;}
    if i==21 {return 16;}
    return 0;
}

// Whitelisted straight-line templates. Local slots are addressed relative
// to the dedicated 32-byte RBP frame; operand pushes grow below it.
#[verified]
#[total]
fn template(word:u16)->u64 {
    let op:u16=word%256;
    let arg:u64=cast::<u64>(word/256);
    if op==1 {return 0x9090900000000068 | (arg<<8);}
    if op==2 {return 0x90909090900075ff | ((arg*8)<<16);}
    if op==3 {return 0x909050c801485859;}
    if op==4 {return 0x909050c829485859;}
    if op==5 {return 0x9050c1af0f485859;}
    if op==6 {return 0x9090900045894858 | ((arg*8)<<32);}
    // This branch is reached only for validated final HALT.
    if op==7 {return 0x050f0000003cb85f;}
    return 0;
}

// At most 39 words, assembled in increasing index order. Invalid bytecode
// suppresses every word, including the header. Inactive output is zero.
// Callers must stage all active words before creating a target file.
#[verified]
#[total]
pub fn emit_word(code:[u64;4],used:u64,index:u64)->ImageWord
    ensures {result.error<=BAD_HALT}
    ensures {result.error!=0 || (result.total>=200 && result.total<=312 && result.total%8==0)}
    ensures {result.error!=0 || (used>=4 && used<=32 && used%2==0 && result.total==184+(used/2)*8)}
    ensures {result.error==0 || (result.total==0 && result.bits==0)}
    ensures {result.error!=0 || index<result.total/8 || result.bits==0}
{
    let error:u8=validate(code,used);
    if error!=0 {return new ImageWord{bits:0,total:0,error};}
    // Reassert bounds locally rather than requiring a caller contract.
    if used<4 || used>32 || used%2!=0 {
        return new ImageWord{bits:0,total:0,error:BAD_LENGTH};
    }
    let n:u64=used/2;
    let total:u64=184+n*8;
    if index>=total/8 {return new ImageWord{bits:0,total,error:0};}
    if index<22 {return new ImageWord{bits:header(index,total),total,error:0};}
    if index==22 {return new ImageWord{bits:0x90e5894820ec8348,total,error:0};}
    // sub rsp,32 ; mov rbp,rsp ; nop
    let at:u64=index-23;
    if at>=16 {return new ImageWord{bits:0,total:0,error:BAD_LENGTH};}
    return new ImageWord{bits:template(instruction(code,at)),total,error:0};
}
