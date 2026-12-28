// A tiny compiler-owned expression DAG: LITERAL(7), LOAD(a), ADD(0,1).
// Ordinary source contracts/indices; no heap or host pointer.
mod outcome;
mod mini_ast;
use crate::outcome::Option;
use crate::outcome::Result;
use crate::mini_ast::Arena;
use crate::mini_ast::Added;
use crate::mini_ast::AstNode;
use crate::mini_ast::AstVisit;
use crate::mini_ast::AstId;
use crate::mini_ast::SymbolTable;
use crate::mini_ast::SymbolId;
use crate::mini_ast::LITERAL;
use crate::mini_ast::LOAD;
use crate::mini_ast::ADD;
use crate::mini_ast::FULL;
use crate::mini_ast::empty;
use crate::mini_ast::append;
use crate::mini_ast::get;
use crate::mini_ast::next;
use crate::mini_ast::symbols_empty;
use crate::mini_ast::symbol_declare;
use crate::mini_ast::symbol_lookup;

#[verified]
#[total]
fn main() -> u64
    ensures { result==42 }
{
    let symbols= symbols_empty();
    let declared= symbol_declare(symbols,97);
    assert(is_variant(declared,Result::<SymbolTable,u8>::Ok));
    let table=payload(declared,Result::<SymbolTable,u8>::Ok,0);
    let known=symbol_lookup(table,97);
    assert(is_variant(known,Option::<SymbolId>::Some));
    let slot=payload(known,Option::<SymbolId>::Some,0);
    assert(slot.slot==0);
    assert(is_variant(symbol_lookup(table,98),Option::<SymbolId>::None));
    let stale=new AstNode{tag:255,a:255,b:255}; let initial=empty::<const 3>([stale,stale,stale]);
    let first=append::<const 3>(initial,LITERAL,7,0);
    assert(is_variant(first,Result::<Added<const 3>,u8>::Ok));
    let a=payload(first,Result::<Added<const 3>,u8>::Ok,0);
    let second=append::<const 3>(a.arena,LOAD,slot.slot,0);
    assert(is_variant(second,Result::<Added<const 3>,u8>::Ok));
    let b=payload(second,Result::<Added<const 3>,u8>::Ok,0);
    let third=append::<const 3>(b.arena,ADD,a.id.index,b.id.index);
    assert(is_variant(third,Result::<Added<const 3>,u8>::Ok));
    let c=payload(third,Result::<Added<const 3>,u8>::Ok,0);
    let found=get::<const 3>(c.arena,c.id);
    assert(is_variant(found,Option::<AstNode>::Some));
    let node=payload(found,Option::<AstNode>::Some,0);
    assert(node.tag==ADD && node.a==0 && node.b==1);
    let visited=next::<const 3>(c.arena,2);
    assert(is_variant(visited,Option::<AstVisit>::Some));
    assert(payload(visited,Option::<AstVisit>::Some,0).next==3);
    assert(is_variant(next::<const 3>(c.arena,3),Option::<AstVisit>::None));
    let denied=append::<const 3>(c.arena,LITERAL,5,0);
    assert(is_variant(denied,Result::<Added<const 3>,u8>::Err));
    assert(payload(denied,Result::<Added<const 3>,u8>::Err,0)==FULL);
    assert(initial.used==0 && initial.nodes[0].tag==255);
    assert(a.arena.used==1 && a.arena.nodes[1].tag==255);
    return 42;
}
