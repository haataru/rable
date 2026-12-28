// A real tiny compiler in Rable, not an evaluator. Three separate stages:
// runtime tokenization, typed AST/symbol construction, then stack bytecode.
// Every instruction is exactly two bytes; the second is a literal or slot,
// otherwise zero. The VM's arithmetic is modulo 2^64. Compiler does no
// source arithmetic. Failed compilation returns an empty zero-filled image.
use crate::outcome::Result;
use crate::outcome::Option;
use crate::mini_ast::Arena;
use crate::mini_ast::Added;
use crate::mini_ast::AstNode;

use crate::mini_ast::SymbolTable;
use crate::mini_ast::SymbolId;
use crate::mini_ast::empty;
use crate::mini_ast::append;
use crate::mini_ast::symbols_empty;
use crate::mini_ast::symbol_lookup;
use crate::mini_ast::symbol_declare;
use crate::mini_ast::LITERAL;
use crate::mini_ast::LOAD;
use crate::mini_ast::ADD;
use crate::mini_ast::SUB;
use crate::mini_ast::MUL;
use crate::mini_ast::FULL;
use crate::mini_ast::SYMBOL_DUPLICATE;
use crate::mini_lexer::lex;
use crate::mini_lexer::Token;
use crate::mini_lexer::EOF;
use crate::mini_lexer::LET;
use crate::mini_lexer::RETURN;
use crate::mini_lexer::NAME;
use crate::mini_lexer::NUMBER;
use crate::mini_lexer::EQUAL;
use crate::mini_lexer::SEMICOLON;
use crate::mini_lexer::PLUS;
use crate::mini_lexer::MINUS;
use crate::mini_lexer::STAR;
use crate::mini_lexer::BAD;

pub const SYNTAX:u8=1;
pub const UNKNOWN_NAME:u8=2;
pub const DUPLICATE_NAME:u8=3;
pub const CAPACITY:u8=4;
pub const LEXICAL:u8=5;
pub const TOO_LONG:u8=6;
pub const INTERNAL:u8=7;
pub const STORE:u8=6;
pub const HALT:u8=7;

pub struct Program { words:[u16;16], used:u64, error:u8 }
pub struct Parsed { arena:Arena<const 8>, stores:[u8;4], stored:u64, error:u8 }
struct Atom {tag:u8,arg:u8,next:u64,error:u8}
struct Expression { arena:Arena<const 8>, root:u8,next:u64,error:u8 }

#[verified]
#[total]
fn parse_atom(src:[u64;8],used:u64,at:u64,symbols:SymbolTable)->Atom
    requires { at<=used && used<=64 }
    ensures { at<=result.next && result.next<=used && result.error<=LEXICAL }
    ensures { result.error!=0 || (result.next>at && (result.tag==LITERAL || result.tag==LOAD)) }
    ensures { result.error!=0 || result.tag!=LOAD || result.arg<4 }
{
    let t:Token=lex(src,used,at);
    if t.kind==BAD { return new Atom{tag:0,arg:0,next:t.next,error:LEXICAL}; }
    if t.kind==NUMBER { return new Atom{tag:LITERAL,arg:t.value,next:t.next,error:0}; }
    if t.kind==NAME {
        match symbol_lookup(symbols,t.value) {
            Option::<SymbolId>::Some(id)=> {
                if id.slot>=4 { return new Atom{tag:0,arg:0,next:t.next,error:UNKNOWN_NAME}; }
                return new Atom{tag:LOAD,arg:id.slot,next:t.next,error:0};
            },
            Option::<SymbolId>::None=>{return new Atom{tag:0,arg:0,next:t.next,error:UNKNOWN_NAME};},
        }
    }
    return new Atom{tag:0,arg:0,next:t.next,error:SYNTAX};
}

#[verified]
#[total]
fn append_error(e:u8)->u8
    ensures { result==CAPACITY || result==INTERNAL }
{ if e==FULL {return CAPACITY;} return INTERNAL; }

// The arena module proves exact node contents, validity, frame and error
// priority. Parsing needs only the new ID and bounded frontier when it calls
// that same implementation; avoid duplicating whole array proof assumptions
// at each control-flow branch of the parser.
#[verified]
#[total]
fn parser_append(arena:Arena<const 8>,tag:u8,a:u8,b:u8)->Result<Added<const 8>,u8>
    ensures { !is_variant(result,Result::<Added<const 8>,u8>::Ok) ||
        (payload(result,Result::<Added<const 8>,u8>::Ok,0).arena.used<=8 &&
         payload(result,Result::<Added<const 8>,u8>::Ok,0).arena.used==arena.used+1 &&
         cast::<u64>(payload(result,Result::<Added<const 8>,u8>::Ok,0).id.index)==arena.used) }
{
    return append::<const 8>(arena,tag,a,b);
}
#[verified]
#[total]
fn expression(src:&[u64;8],used:u64,start:u64,backing:Arena<const 8>,symbols:SymbolTable)->Expression
    requires { start<=used && used<=64 && backing.used<=8 }
    ensures { start<=result.next && result.next<=used && result.arena.used<=8 && result.error<=INTERNAL }
    ensures { result.error!=TOO_LONG }
    ensures { result.error!=0 || (result.next>start && cast::<u64>(result.root)<result.arena.used) }
{
    let first= parse_atom(*src,used,start,symbols);
    if first.error!=0 {return new Expression{arena:backing,root:0,next:first.next,error:first.error};}
    let mut arena=backing;
    let mut root:u8=0;
    match parser_append(arena,first.tag,first.arg,0) {
        Result::<Added<const 8>,u8>::Ok(a)=>{
            arena=a.arena;root=a.id.index;
        },
        Result::<Added<const 8>,u8>::Err(e)=>{
            return new Expression{arena,root,next:first.next,error:append_error(e)};
        },
    }
    if arena.used>8 || cast::<u64>(root)>=arena.used {
        return new Expression{arena:backing,root:0,next:first.next,error:INTERNAL};
    }
    let mut at:u64=first.next;
    while at<used
        invariant { start<at && at<=used && arena.used<=8 && cast::<u64>(root)<arena.used }
        decreases { used-at }
    {
        let op=lex(*src,used,at);
        if op.kind==BAD {return new Expression{arena,root,next:op.next,error:LEXICAL};}
        let mut tag:u8=0;
        if op.kind==PLUS {tag=ADD;}
        if op.kind==MINUS {tag=SUB;}
        if op.kind==STAR {tag=MUL;}
        if tag==0 {break;}
        let atom=parse_atom(*src,used,op.next,symbols);
        if atom.error!=0 {return new Expression{arena,root,next:atom.next,error:atom.error};}
        let mut rhs:u8=0;
        match parser_append(arena,atom.tag,atom.arg,0) {
            Result::<Added<const 8>,u8>::Ok(a)=>{arena=a.arena;rhs=a.id.index;},
            Result::<Added<const 8>,u8>::Err(e)=>{return new Expression{arena,root,next:atom.next,error:append_error(e)};},
        }
        if arena.used>8 || cast::<u64>(rhs)>=arena.used || cast::<u64>(root)>=arena.used {
            return new Expression{arena:backing,root:0,next:atom.next,error:INTERNAL};
        }
        match parser_append(arena,tag,root,rhs) {
            Result::<Added<const 8>,u8>::Ok(a)=>{arena=a.arena;root=a.id.index;},
            Result::<Added<const 8>,u8>::Err(e)=>{return new Expression{arena,root,next:atom.next,error:append_error(e)};},
        }
        if arena.used>8 || cast::<u64>(root)>=arena.used {
            return new Expression{arena:backing,root:0,next:atom.next,error:INTERNAL};
        }
        at=atom.next;
    }
    return new Expression{arena,root,next:at,error:0};
}

#[verified]
#[total]
fn parsed_error(arena:Arena<const 8>,stores:[u8;4],stored:u64,error:u8)->Parsed
    requires { arena.used<=8 && stored<=4 && error>0 && error<=INTERNAL }
    ensures { result.arena.used<=8 && result.stored==stored && result.error==error }
{ return new Parsed{arena,stores,stored,error}; }

// Each store marker is root*8+(slot+1), in source order.
// A binding becomes visible only after its initializer and semicolon.
#[verified]
#[total]
pub fn parse_source(src:[u64;8],used:u64)->Parsed
    ensures { result.arena.used<=8 && result.stored<=4 && result.error<=INTERNAL }
    ensures { (result.error==TOO_LONG)==(used>64) }
    ensures { result.error!=0 || result.arena.used>0 }
{
    let z:AstNode=new AstNode{tag:0,a:0,b:0};
    let mut arena=empty::<const 8>([z,z,z,z,z,z,z,z]);
    let mut stores:[u8;4]=[0,0,0,0];
    let mut stored:u64=0;
    if used>64 {return parsed_error(arena,stores,stored,TOO_LONG);}
    let mut symbols=symbols_empty();
    let mut at:u64=0;
    while at<used
        invariant { at<=used && arena.used<=8 && stored<=4 }
        decreases { used-at }
    {
        let initial=lex(src,used,at);
        if initial.kind==BAD {return parsed_error(arena,stores,stored,LEXICAL);}
        if initial.kind!=LET && initial.kind!=RETURN {return parsed_error(arena,stores,stored,SYNTAX);}
        let returning:bool=initial.kind==RETURN;
        let mut start:u64=initial.next;
        let mut pending=symbols;
        let mut slot:u8=0;
        if !returning {
            let name=lex(src,used,start);
            if name.kind==BAD {return parsed_error(arena,stores,stored,LEXICAL);}
            if name.kind!=NAME {return parsed_error(arena,stores,stored,SYNTAX);}
            if name.value<97 || name.value>100 {return parsed_error(arena,stores,stored,INTERNAL);}
            slot=name.value-97;
            let equal=lex(src,used,name.next);
            if equal.kind==BAD {return parsed_error(arena,stores,stored,LEXICAL);}
            if equal.kind!=EQUAL {return parsed_error(arena,stores,stored,SYNTAX);}
            match symbol_declare(symbols,name.value) {
                Result::<SymbolTable,u8>::Ok(next)=>{pending=next;},
                Result::<SymbolTable,u8>::Err(e)=>{if e==SYMBOL_DUPLICATE {return parsed_error(arena,stores,stored,DUPLICATE_NAME);} return parsed_error(arena,stores,stored,INTERNAL);},
            }
            start=equal.next;
        }
        let expr=expression(&src,used,start,arena,symbols);
        if expr.error!=0 {return parsed_error(expr.arena,stores,stored,expr.error);}
        let semi=lex(src,used,expr.next);
        if semi.kind==BAD {return parsed_error(expr.arena,stores,stored,LEXICAL);}
        if semi.kind!=SEMICOLON {return parsed_error(expr.arena,stores,stored,SYNTAX);}
        arena=expr.arena;
        if cast::<u64>(expr.root)>=8 || arena.used==0 {return parsed_error(arena,stores,stored,INTERNAL);}
        if returning {
            let end=lex(src,used,semi.next);
            if end.kind==BAD {return parsed_error(arena,stores,stored,LEXICAL);}
            if end.kind!=EOF {return parsed_error(arena,stores,stored,SYNTAX);}
            return new Parsed{arena,stores,stored,error:0};
        }
        if stored==4 || slot>=4 {return parsed_error(arena,stores,stored,INTERNAL);}
        stores[stored]=expr.root*8+slot+1;
        stored=stored+1;
        symbols=pending;
        at=semi.next;
    }
    return parsed_error(arena,stores,stored,SYNTAX);
}

#[verified]
#[total]
fn failed(error:u8)->Program
    requires { error>0 && error<=INTERNAL }
    ensures { result.error==error && result.used==0 }
    ensures { forall k:u64 in 0..16 { result.words[k]==0 } }
{
    return new Program{words:[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],used:0,error};
}

// Independent structural lowering guard: the node IDs must match the
// actual postfix stack, LOAD may reference only a prior STORE, each
// statement leaves one value and exactly one final value reaches HALT.
// Instruction words hold exactly [opcode, operand] in little-endian order.
#[verified]
#[total]
pub fn emit(p:Parsed)->Program
    ensures { p.error==0 || p.error>INTERNAL || result.error==p.error }
    ensures { p.error!=0 || result.error!=TOO_LONG }
    ensures { result.error<=INTERNAL && result.used<=32 && (result.used&1)==0 }
    ensures { result.error!=0 || (result.used>=4 && result.words[(result.used>>1)-1]==cast::<u16>(HALT)) }
    ensures { result.error==0 || result.used==0 }
    ensures { forall k:u64 in 0..16 { k<(result.used>>1) || result.words[k]==0 } }
{
    if p.error!=0 {
        if p.error>INTERNAL {return failed(INTERNAL);}
        return failed(p.error);
    }
    if p.arena.used==0 || p.arena.used>8 || p.stored>4 {return failed(INTERNAL);}
    let mut out:[u16;16]=[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0];
    let mut stack:[u8;16]=[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0];
    let mut locals:[bool;4]=[false,false,false,false];
    let mut depth:u64=0;
    let mut n:u64=0;
    let mut i:u64=0;
    let mut st:u64=0;
    while i<p.arena.used
        invariant { i<=p.arena.used && p.arena.used<=8 && depth<=16 && n<=16 && st<=p.stored && p.stored<=4 }
        invariant { forall k:u64 in 0..16 { k<n || out[k]==0 } }
        decreases { p.arena.used-i }
    {
        if n==16 {return failed(CAPACITY);}
        let node:AstNode=p.arena.nodes[i];
        let tag:u8=node.tag;
        let a:u8=node.a;
        let b:u8=node.b;
        let mut operand:u8=0;
        if tag==LITERAL || tag==LOAD {
            if b!=0 || depth==16 {return failed(INTERNAL);}
            if tag==LOAD {
                if a>=4 {return failed(INTERNAL);}
                if !locals[cast::<u64>(a)] {return failed(INTERNAL);}
            }
            operand=a;
            stack[depth]=cast::<u8>(i);
            depth=depth+1;
        } else {
            if tag!=ADD && tag!=SUB && tag!=MUL {return failed(INTERNAL);}
            if depth<2 {return failed(INTERNAL);}
            if cast::<u64>(a)>=i || cast::<u64>(b)>=i || stack[depth-2]!=a || stack[depth-1]!=b {return failed(INTERNAL);}
            stack[depth-2]=cast::<u8>(i);
            depth=depth-1;
        }
        out[n]=cast::<u16>(tag)+256*cast::<u16>(operand);
        n=n+1;
        if st<p.stored {
            let marker:u8=p.stores[st];
            if marker/8<cast::<u8>(i) {return failed(INTERNAL);}
            if marker/8==cast::<u8>(i) {
                if marker%8==0 || marker%8>4 || depth!=1 || stack[0]!=cast::<u8>(i) {return failed(INTERNAL);}
                let slot:u8=marker%8-1;
                if locals[cast::<u64>(slot)] {return failed(INTERNAL);}
                if n==16 {return failed(CAPACITY);}
                out[n]=cast::<u16>(STORE)+256*cast::<u16>(slot);
                n=n+1;
                depth=0;
                locals[cast::<u64>(slot)]=true;
                st=st+1;
            }
        }
        i=i+1;
    }
    if depth!=1 || n==0 || st!=p.stored {return failed(INTERNAL);}
    if n==16 {return failed(CAPACITY);}
    out[n]=cast::<u16>(HALT);
    return new Program{words:out,used:(n+1)*2,error:0};
}

#[verified]
#[total]
pub fn compile(src:[u64;8],used:u64)->Program
    ensures { (result.error==TOO_LONG)==(used>64) }
    ensures { result.error<=INTERNAL && result.used<=32 && (result.used&1)==0 }
    ensures { result.error!=0 || (result.used>=4 && result.words[(result.used>>1)-1]==cast::<u16>(HALT)) }
    ensures { result.error==0 || result.used==0 }
    ensures { forall k:u64 in 0..16 { k<(result.used>>1) || result.words[k]==0 } }
{ return emit(parse_source(src,used)); }

// Output transport observes a byte, never interprets the program.
#[verified]
#[total]
pub fn byte_at(p:Program,k:u64)->u8
    requires { p.used<=32 }
    ensures { k>=p.used || (k&1)!=0 || result==cast::<u8>(p.words[k>>1]&255) }
    ensures { k>=p.used || (k&1)!=1 || result==cast::<u8>(p.words[k>>1]>>8) }
    ensures { k<p.used || result==0 }
{
    if k>=p.used {return 0;}
    if k%2==0 {return cast::<u8>(p.words[k>>1]&255);}
    return cast::<u8>(p.words[k>>1]>>8);
}