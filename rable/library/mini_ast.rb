use crate::outcome::Option;
use crate::outcome::Result;

// Ordinary compiler arena: stable nominal indices into an append-only, dense
// topological sequence. No reference or recursive allocation is hidden here.
// The current ordinary aggregate ABI admits 32 scalar words. Three separate
// arrays of 16 fields would exceed it, so each Copy node occupies one
// canonical 24-bit record word (tag, a, b). The public logical view is AstNode.
// A future owned Vec<u32> backing can retain this exact representation.
pub const LITERAL:u8 = 1;
pub const LOAD:u8 = 2;
pub const ADD:u8 = 3;
pub const SUB:u8 = 4;
pub const MUL:u8 = 5;
pub const BAD_ARENA:u8 = 1;
pub const FULL:u8 = 2;
pub const BAD_NODE:u8 = 3;

pub struct AstId { index:u8 }
pub struct AstNode { tag:u8, a:u8, b:u8 }
pub struct Arena<const N:u64> { nodes:[u32;N], used:u64 }
pub struct Added<const N:u64> { arena:Arena<const N>, id:AstId }
pub struct AstVisit { id:AstId, node:AstNode, next:u64 }

#[verified]
#[total]
pub fn empty<const N:u64>(backing:[u32;N]) -> Arena<const N>
    requires { N <= 16 }
    ensures { result.used == 0 }
    ensures { forall k:u64 in 0..N { result.nodes[k] == backing[k] } }
{
    return new Arena<const N>{nodes:backing,used:0};
}

#[verified]
#[total]
pub fn pack_node(tag:u8,a:u8,b:u8) -> u32
    ensures { result == cast::<u32>(tag)+256*cast::<u32>(a)+65536*cast::<u32>(b) }
    ensures { result < 16777216 && result % 256 == cast::<u32>(tag) &&
              (result/256)%256 == cast::<u32>(a) && result/65536 == cast::<u32>(b) }
{
    return cast::<u32>(tag)+256*cast::<u32>(a)+65536*cast::<u32>(b);
}

// This view decodes all words, but only valid() authorizes an active cell.
// The high byte of an invalid word is never treated as another node.
#[verified]
#[total]
pub fn decode_node(word:u32) -> AstNode
    ensures { cast::<u32>(result.tag) == word%256 }
    ensures { cast::<u32>(result.a) == (word/256)%256 }
    ensures { cast::<u32>(result.b) == (word/65536)%256 }
{
    return new AstNode { tag:cast::<u8>(word%256),
                         a:cast::<u8>((word/256)%256),
                         b:cast::<u8>((word/65536)%256) };
}

#[verified]
#[total]
fn well_node(word:u32,pos:u64) -> bool
    ensures { result == (word < 16777216 &&
        ((word%256 == 1 && word/65536 == 0) ||
         (word%256 == 2 && (word/256)%256 < 4 && word/65536 == 0) ||
         (word%256 >= 3 && word%256 <= 5 && cast::<u64>((word/256)%256) < pos && cast::<u64>(word/65536) < pos))) }
{
    if word >= 16777216 { return false; }
    let tag = word%256;
    let a = (word/256)%256;
    let b = word/65536;
    return (tag == 1 && b == 0) ||
           (tag == 2 && a < 4 && b == 0) ||
           (tag >= 3 && tag <= 5 && cast::<u64>(a) < pos && cast::<u64>(b) < pos);
}

// Each child of a binary expression must have a strictly smaller index;
// a self-edge, forward edge or cycle therefore cannot occur in a valid arena.
// Inactive backing cells are intentionally excluded, even if malformed.
#[verified]
#[total]
pub fn valid<const N:u64>(arena:Arena<const N>) -> bool
    requires { N <= 16 }
    ensures { result == (arena.used <= N && (forall k:u64 in 0..N { k >= arena.used || (arena.nodes[k] < 16777216 &&
        ((arena.nodes[k]%256 == 1 && arena.nodes[k]/65536 == 0) ||
         (arena.nodes[k]%256 == 2 && (arena.nodes[k]/256)%256 < 4 && arena.nodes[k]/65536 == 0) ||
         (arena.nodes[k]%256 >= 3 && arena.nodes[k]%256 <= 5 && cast::<u64>((arena.nodes[k]/256)%256) < k && cast::<u64>(arena.nodes[k]/65536) < k))) })) }
{
    if arena.used > N { return false; }
    let mut i:u64=0;
    while i < arena.used
        invariant { i <= arena.used && arena.used <= N }
        invariant { (forall k:u64 in 0..N { k >= i || (arena.nodes[k] < 16777216 &&
        ((arena.nodes[k]%256 == 1 && arena.nodes[k]/65536 == 0) ||
         (arena.nodes[k]%256 == 2 && (arena.nodes[k]/256)%256 < 4 && arena.nodes[k]/65536 == 0) ||
         (arena.nodes[k]%256 >= 3 && arena.nodes[k]%256 <= 5 && cast::<u64>((arena.nodes[k]/256)%256) < k && cast::<u64>(arena.nodes[k]/65536) < k))) }) }
        decreases { arena.used-i }
    {
        if !well_node(arena.nodes[i],i) { return false; }
        i=i+1;
    }
    return true;
}

// All rejection paths have no returned arena, hence cannot manufacture an
// index or a partially committed node. The argument is a Copy value and the
// caller's previous arena stays intact. Error priority is malformed arena,
// capacity, then malformed node.
#[verified]
#[total]
pub fn append<const N:u64>(arena:Arena<const N>,tag:u8,a:u8,b:u8) -> Result<Added<const N>,u8>
    requires { N <= 16 }
    ensures { is_variant(result,Result::<Added<const N>,u8>::Ok) == ((arena.used <= N && (forall k:u64 in 0..N { k >= arena.used || (arena.nodes[k] < 16777216 &&
        ((arena.nodes[k]%256 == 1 && arena.nodes[k]/65536 == 0) ||
         (arena.nodes[k]%256 == 2 && (arena.nodes[k]/256)%256 < 4 && arena.nodes[k]/65536 == 0) ||
         (arena.nodes[k]%256 >= 3 && arena.nodes[k]%256 <= 5 && cast::<u64>((arena.nodes[k]/256)%256) < k && cast::<u64>(arena.nodes[k]/65536) < k))) })) && arena.used < N && ((tag == LITERAL && b == 0) || (tag == LOAD && a < 4 && b == 0) ||
      (tag >= ADD && tag <= MUL && cast::<u64>(a) < arena.used && cast::<u64>(b) < arena.used))) }
    ensures { is_variant(result,Result::<Added<const N>,u8>::Ok) || ((!(arena.used <= N && (forall k:u64 in 0..N { k >= arena.used || (arena.nodes[k] < 16777216 &&
        ((arena.nodes[k]%256 == 1 && arena.nodes[k]/65536 == 0) ||
         (arena.nodes[k]%256 == 2 && (arena.nodes[k]/256)%256 < 4 && arena.nodes[k]/65536 == 0) ||
         (arena.nodes[k]%256 >= 3 && arena.nodes[k]%256 <= 5 && cast::<u64>((arena.nodes[k]/256)%256) < k && cast::<u64>(arena.nodes[k]/65536) < k))) })) && payload(result,Result::<Added<const N>,u8>::Err,0) == BAD_ARENA) ||
               ((arena.used <= N && (forall k:u64 in 0..N { k >= arena.used || (arena.nodes[k] < 16777216 &&
        ((arena.nodes[k]%256 == 1 && arena.nodes[k]/65536 == 0) ||
         (arena.nodes[k]%256 == 2 && (arena.nodes[k]/256)%256 < 4 && arena.nodes[k]/65536 == 0) ||
         (arena.nodes[k]%256 >= 3 && arena.nodes[k]%256 <= 5 && cast::<u64>((arena.nodes[k]/256)%256) < k && cast::<u64>(arena.nodes[k]/65536) < k))) })) && arena.used == N && payload(result,Result::<Added<const N>,u8>::Err,0) == FULL) ||
               ((arena.used <= N && (forall k:u64 in 0..N { k >= arena.used || (arena.nodes[k] < 16777216 &&
        ((arena.nodes[k]%256 == 1 && arena.nodes[k]/65536 == 0) ||
         (arena.nodes[k]%256 == 2 && (arena.nodes[k]/256)%256 < 4 && arena.nodes[k]/65536 == 0) ||
         (arena.nodes[k]%256 >= 3 && arena.nodes[k]%256 <= 5 && cast::<u64>((arena.nodes[k]/256)%256) < k && cast::<u64>(arena.nodes[k]/65536) < k))) })) && arena.used < N && !((tag == LITERAL && b == 0) || (tag == LOAD && a < 4 && b == 0) ||
      (tag >= ADD && tag <= MUL && cast::<u64>(a) < arena.used && cast::<u64>(b) < arena.used)) && payload(result,Result::<Added<const N>,u8>::Err,0) == BAD_NODE)) }
    ensures { !is_variant(result,Result::<Added<const N>,u8>::Ok) || (payload(result,Result::<Added<const N>,u8>::Ok,0).arena.used == arena.used+1 &&
       cast::<u64>(payload(result,Result::<Added<const N>,u8>::Ok,0).id.index) == arena.used) }
    ensures { !is_variant(result,Result::<Added<const N>,u8>::Ok) || payload(result,Result::<Added<const N>,u8>::Ok,0).arena.used <= N }
    ensures { !is_variant(result,Result::<Added<const N>,u8>::Ok) || payload(result,Result::<Added<const N>,u8>::Ok,0).arena.nodes[arena.used] ==
       cast::<u32>(tag)+256*cast::<u32>(a)+65536*cast::<u32>(b) }
    ensures { !is_variant(result,Result::<Added<const N>,u8>::Ok) || (forall k:u64 in 0..N {
      k == arena.used || payload(result,Result::<Added<const N>,u8>::Ok,0).arena.nodes[k] == arena.nodes[k]
    }) }
    ensures { !is_variant(result,Result::<Added<const N>,u8>::Ok) || (payload(result,Result::<Added<const N>,u8>::Ok,0).arena.used <= N && (forall k:u64 in 0..N { k >= payload(result,Result::<Added<const N>,u8>::Ok,0).arena.used || (payload(result,Result::<Added<const N>,u8>::Ok,0).arena.nodes[k] < 16777216 &&
        ((payload(result,Result::<Added<const N>,u8>::Ok,0).arena.nodes[k]%256 == 1 && payload(result,Result::<Added<const N>,u8>::Ok,0).arena.nodes[k]/65536 == 0) ||
         (payload(result,Result::<Added<const N>,u8>::Ok,0).arena.nodes[k]%256 == 2 && (payload(result,Result::<Added<const N>,u8>::Ok,0).arena.nodes[k]/256)%256 < 4 && payload(result,Result::<Added<const N>,u8>::Ok,0).arena.nodes[k]/65536 == 0) ||
         (payload(result,Result::<Added<const N>,u8>::Ok,0).arena.nodes[k]%256 >= 3 && payload(result,Result::<Added<const N>,u8>::Ok,0).arena.nodes[k]%256 <= 5 && cast::<u64>((payload(result,Result::<Added<const N>,u8>::Ok,0).arena.nodes[k]/256)%256) < k && cast::<u64>(payload(result,Result::<Added<const N>,u8>::Ok,0).arena.nodes[k]/65536) < k))) })) }
{
    if !valid::<const N>(arena) { return Result::<Added<const N>,u8>::Err(BAD_ARENA); }
    if arena.used == N { return Result::<Added<const N>,u8>::Err(FULL); }
    if !((tag == LITERAL && b == 0) || (tag == LOAD && a < 4 && b == 0) ||
      (tag >= ADD && tag <= MUL && cast::<u64>(a) < arena.used && cast::<u64>(b) < arena.used)) { return Result::<Added<const N>,u8>::Err(BAD_NODE); }
    let word=pack_node(tag,a,b);
    let id = new AstId{index:cast::<u8>(arena.used)};
    let mut next = arena;
    next.nodes[next.used]=word;
    next.used=next.used+1;
    return Result::<Added<const N>,u8>::Ok(new Added<const N>{arena:next,id:id});
}

// IDs are scoped to a particular arena's state; this is not a generative
// inter-arena token. Any forged/unallocated index or malformed arena returns
// None, before attempting an indexed load.
#[verified]
#[total]
pub fn get<const N:u64>(arena:Arena<const N>,id:AstId) -> Option<AstNode>
    requires { N <= 16 }
    ensures { is_variant(result,Option::<AstNode>::Some) == ((arena.used <= N && (forall k:u64 in 0..N { k >= arena.used || (arena.nodes[k] < 16777216 &&
        ((arena.nodes[k]%256 == 1 && arena.nodes[k]/65536 == 0) ||
         (arena.nodes[k]%256 == 2 && (arena.nodes[k]/256)%256 < 4 && arena.nodes[k]/65536 == 0) ||
         (arena.nodes[k]%256 >= 3 && arena.nodes[k]%256 <= 5 && cast::<u64>((arena.nodes[k]/256)%256) < k && cast::<u64>(arena.nodes[k]/65536) < k))) })) && cast::<u64>(id.index) < arena.used) }
    ensures { !is_variant(result,Option::<AstNode>::Some) || cast::<u32>(payload(result,Option::<AstNode>::Some,0).tag) == arena.nodes[cast::<u64>(id.index)]%256 }
    ensures { !is_variant(result,Option::<AstNode>::Some) || cast::<u32>(payload(result,Option::<AstNode>::Some,0).a) == (arena.nodes[cast::<u64>(id.index)]/256)%256 }
    ensures { !is_variant(result,Option::<AstNode>::Some) || cast::<u32>(payload(result,Option::<AstNode>::Some,0).b) == arena.nodes[cast::<u64>(id.index)]/65536 }
    ensures { !is_variant(result,Option::<AstNode>::Some) || payload(result,Option::<AstNode>::Some,0).tag < ADD ||
       (cast::<u64>(payload(result,Option::<AstNode>::Some,0).a)<cast::<u64>(id.index) &&
        cast::<u64>(payload(result,Option::<AstNode>::Some,0).b)<cast::<u64>(id.index)) }
{
    if !valid::<const N>(arena) || cast::<u64>(id.index) >= arena.used { return Option::<AstNode>::None; }
    return Option::<AstNode>::Some(decode_node(arena.nodes[cast::<u64>(id.index)]));
}

// Traversal in dependency order: every binary child has already been seen.
// This works for shared subexpressions (DAG), not only trees; source parser
// may further require single-use trees for direct stack-code emission.
#[verified]
#[total]
pub fn next<const N:u64>(arena:Arena<const N>,position:u64) -> Option<AstVisit>
    requires { N <= 16 }
    ensures { is_variant(result,Option::<AstVisit>::Some) == ((arena.used <= N && (forall k:u64 in 0..N { k >= arena.used || (arena.nodes[k] < 16777216 &&
        ((arena.nodes[k]%256 == 1 && arena.nodes[k]/65536 == 0) ||
         (arena.nodes[k]%256 == 2 && (arena.nodes[k]/256)%256 < 4 && arena.nodes[k]/65536 == 0) ||
         (arena.nodes[k]%256 >= 3 && arena.nodes[k]%256 <= 5 && cast::<u64>((arena.nodes[k]/256)%256) < k && cast::<u64>(arena.nodes[k]/65536) < k))) })) && position < arena.used) }
    ensures { !is_variant(result,Option::<AstVisit>::Some) ||
        (cast::<u64>(payload(result,Option::<AstVisit>::Some,0).id.index) == position &&
         payload(result,Option::<AstVisit>::Some,0).next == position+1 &&
         payload(result,Option::<AstVisit>::Some,0).next <= arena.used) }
    ensures { !is_variant(result,Option::<AstVisit>::Some) ||
        (cast::<u32>(payload(result,Option::<AstVisit>::Some,0).node.tag) == arena.nodes[position]%256 &&
         cast::<u32>(payload(result,Option::<AstVisit>::Some,0).node.a) == (arena.nodes[position]/256)%256 &&
         cast::<u32>(payload(result,Option::<AstVisit>::Some,0).node.b) == arena.nodes[position]/65536) }
{
    if !valid::<const N>(arena) || position >= arena.used { return Option::<AstVisit>::None; }
    return Option::<AstVisit>::Some(new AstVisit{
        id:new AstId{index:cast::<u8>(position)},node:decode_node(arena.nodes[position]),next:position+1});
}

// Four source-level names a..d. The fixed bounded interner is a bitset and
// name-to-slot mapping, not a heap map; parser lookup checks declaration
// before constructing LOAD. No forward declarations or duplicate names.
pub struct SymbolTable { mask:u8 }
pub struct SymbolId { slot:u8 }
pub const SYMBOL_BAD_TABLE:u8=1;
pub const SYMBOL_BAD_NAME:u8=2;
pub const SYMBOL_DUPLICATE:u8=3;

#[verified]
#[total]
pub fn symbols_empty() -> SymbolTable
    ensures { result.mask == 0 }
{
    return new SymbolTable{mask:0};
}

#[verified]
#[total]
fn symbol_flag(name:u8) -> u8
    ensures { (name==97 && result==1) || (name==98 && result==2) ||
              (name==99 && result==4) || (name==100 && result==8) ||
              ((name<97 || name>100) && result==0) }
{
    if name==97 {return 1;}
    if name==98 {return 2;}
    if name==99 {return 4;}
    if name==100 {return 8;}
    return 0;
}

#[verified]
#[total]
pub fn symbol_lookup(table:SymbolTable,name:u8) -> Option<SymbolId>
    ensures { is_variant(result,Option::<SymbolId>::Some) ==
       (table.mask <= 15 && ((name==97 && (table.mask & 1)!=0) ||
             (name==98 && (table.mask & 2)!=0) || (name==99 && (table.mask & 4)!=0) ||
             (name==100 && (table.mask & 8)!=0))) }
    ensures { !is_variant(result,Option::<SymbolId>::Some) ||
              payload(result,Option::<SymbolId>::Some,0).slot == name-97 }
{
    if table.mask>15 || name<97 || name>100 {return Option::<SymbolId>::None;}
    let flag=symbol_flag(name);
    if (table.mask & flag) == 0 {return Option::<SymbolId>::None;}
    return Option::<SymbolId>::Some(new SymbolId{slot:name-97});
}

#[verified]
#[total]
pub fn symbol_declare(table:SymbolTable,name:u8) -> Result<SymbolTable,u8>
    ensures { is_variant(result,Result::<SymbolTable,u8>::Ok) ==
       (table.mask<=15 && ((name==97 && (table.mask & 1)==0) ||
          (name==98 && (table.mask & 2)==0) || (name==99 && (table.mask & 4)==0) ||
          (name==100 && (table.mask & 8)==0))) }
    ensures { !is_variant(result,Result::<SymbolTable,u8>::Ok) ||
       (payload(result,Result::<SymbolTable,u8>::Ok,0).mask<=15 &&
        ((name==97 && payload(result,Result::<SymbolTable,u8>::Ok,0).mask==(table.mask | 1)) ||
         (name==98 && payload(result,Result::<SymbolTable,u8>::Ok,0).mask==(table.mask | 2)) ||
         (name==99 && payload(result,Result::<SymbolTable,u8>::Ok,0).mask==(table.mask | 4)) ||
         (name==100 && payload(result,Result::<SymbolTable,u8>::Ok,0).mask==(table.mask | 8)))) }
    ensures { !is_variant(result,Result::<SymbolTable,u8>::Err) ||
       ((table.mask>15 && payload(result,Result::<SymbolTable,u8>::Err,0)==SYMBOL_BAD_TABLE) ||
        (table.mask<=15 && (name<97 || name>100) &&
         payload(result,Result::<SymbolTable,u8>::Err,0)==SYMBOL_BAD_NAME) ||
        (table.mask<=15 && name>=97 && name<=100 &&
         payload(result,Result::<SymbolTable,u8>::Err,0)==SYMBOL_DUPLICATE)) }
{
    if table.mask>15 {return Result::<SymbolTable,u8>::Err(SYMBOL_BAD_TABLE);}
    if name<97 || name>100 {return Result::<SymbolTable,u8>::Err(SYMBOL_BAD_NAME);}
    let flag=symbol_flag(name);
    if (table.mask & flag) != 0 {return Result::<SymbolTable,u8>::Err(SYMBOL_DUPLICATE);}
    return Result::<SymbolTable,u8>::Ok(new SymbolTable{mask:table.mask | flag});
}

