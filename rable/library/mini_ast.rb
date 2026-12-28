use crate::outcome::Option;
use crate::outcome::Result;

// Ordinary compiler arena: stable nominal indices into an append-only, dense
// topological sequence of Copy node records. No reference or recursive allocation.
// First ordinary aggregate profile uses at most eight nodes; a larger dynamic
// Vec-backed arena needs owner+ordinary-function composition not yet admitted.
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
pub struct Arena<const N:u64> { nodes:[AstNode;N], used:u64 }
pub struct Added<const N:u64> { arena:Arena<const N>, id:AstId }
pub struct AstVisit { id:AstId, node:AstNode, next:u64 }

#[verified]
#[total]
pub fn empty<const N:u64>(backing:[AstNode;N]) -> Arena<const N>
    requires { N <= 8 }
    ensures { result.used == 0 }
    ensures { forall k:u64 in 0..N { result.nodes[k].tag == backing[k].tag } }
    ensures { forall k:u64 in 0..N { result.nodes[k].a == backing[k].a } }
    ensures { forall k:u64 in 0..N { result.nodes[k].b == backing[k].b } }
{
    return new Arena<const N>{nodes:backing,used:0};
}

// Optional exact compact serialization of a logical node (not the arena's
// in-memory representation). All three bytes are preserved independently.
#[verified]
#[total]
pub fn pack_node(tag:u8,a:u8,b:u8) -> u32
    ensures { result == (cast::<u32>(a) | (cast::<u32>(b) << 8) | (cast::<u32>(tag) << 16)) }
    ensures { result < 16777216 && (result >> 16) == cast::<u32>(tag) &&
              (result & 255) == cast::<u32>(a) && ((result >> 8) & 255) == cast::<u32>(b) }
{
    return (cast::<u32>(a) | (cast::<u32>(b) << 8) | (cast::<u32>(tag) << 16));
}

// Decode a serialized word's three bytes; high bits are ignored by this
// view. The arena uses logical records, and valid() decides admissibility.
#[verified]
#[total]
pub fn decode_node(word:u32) -> AstNode
    ensures { cast::<u32>(result.tag) == ((word >> 16) & 255) }
    ensures { cast::<u32>(result.a) == (word & 255) }
    ensures { cast::<u32>(result.b) == ((word >> 8) & 255) }
{
    return new AstNode { tag:cast::<u8>((word >> 16) & 255),
                         a:cast::<u8>(word & 255),
                         b:cast::<u8>((word >> 8) & 255) };
}

#[verified]
#[total]
fn well_node(node:AstNode,pos:u64) -> bool
    ensures { result == ((node.tag == LITERAL && node.b == 0) ||
         (node.tag == LOAD && node.a < 4 && node.b == 0) ||
         (node.tag >= ADD && node.tag <= MUL && cast::<u64>(node.a) < pos && cast::<u64>(node.b) < pos)) }
{
    return ((node.tag == LITERAL && node.b == 0) ||
         (node.tag == LOAD && node.a < 4 && node.b == 0) ||
         (node.tag >= ADD && node.tag <= MUL && cast::<u64>(node.a) < pos && cast::<u64>(node.b) < pos));
}

// A binary node's children have smaller stable indices. A valid arena is
// acyclic even if two parents share a child; inactive records have no meaning.
#[verified]
#[total]
pub fn valid<const N:u64>(arena:Arena<const N>) -> bool
    requires { N <= 8 }
    ensures { result == (arena.used <= N && (forall k:u64 in 0..N { k >= arena.used || ((arena.nodes[k].tag == LITERAL && arena.nodes[k].b == 0) ||
         (arena.nodes[k].tag == LOAD && arena.nodes[k].a < 4 && arena.nodes[k].b == 0) ||
         (arena.nodes[k].tag >= ADD && arena.nodes[k].tag <= MUL && cast::<u64>(arena.nodes[k].a) < k && cast::<u64>(arena.nodes[k].b) < k)) })) }
{
    if arena.used>N { return false; }
    let mut i:u64=0;
    while i<arena.used
        invariant { i<=arena.used && arena.used<=N }
        invariant { (forall k:u64 in 0..N { k >= i || ((arena.nodes[k].tag == LITERAL && arena.nodes[k].b == 0) ||
         (arena.nodes[k].tag == LOAD && arena.nodes[k].a < 4 && arena.nodes[k].b == 0) ||
         (arena.nodes[k].tag >= ADD && arena.nodes[k].tag <= MUL && cast::<u64>(arena.nodes[k].a) < k && cast::<u64>(arena.nodes[k].b) < k)) }) }
        decreases { arena.used-i }
    {
        if !well_node(arena.nodes[i],i) {return false;}
        i=i+1;
    }
    return true;
}

// Rejection returns a typed error and never a new index. The earlier arena
// is a Copy value, and cannot be mutated by this append. Error priority is
// malformed arena, full capacity, invalid node.
#[verified]
#[total]
pub fn append<const N:u64>(arena:Arena<const N>,tag:u8,a:u8,b:u8) -> Result<Added<const N>,u8>
    requires { N <= 8 }
    ensures { (is_variant(result,Result::<Added<const N>,u8>::Err) && payload(result,Result::<Added<const N>,u8>::Err,0) == BAD_ARENA) == !(arena.used <= N && (forall k:u64 in 0..N { k >= arena.used || ((arena.nodes[k].tag == LITERAL && arena.nodes[k].b == 0) ||
         (arena.nodes[k].tag == LOAD && arena.nodes[k].a < 4 && arena.nodes[k].b == 0) ||
         (arena.nodes[k].tag >= ADD && arena.nodes[k].tag <= MUL && cast::<u64>(arena.nodes[k].a) < k && cast::<u64>(arena.nodes[k].b) < k)) })) }
    ensures { !is_variant(result,Result::<Added<const N>,u8>::Err) || payload(result,Result::<Added<const N>,u8>::Err,0) != FULL || arena.used == N }
    ensures { !is_variant(result,Result::<Added<const N>,u8>::Err) || payload(result,Result::<Added<const N>,u8>::Err,0) != BAD_NODE || arena.used < N }
    ensures { !is_variant(result,Result::<Added<const N>,u8>::Ok) || ((tag == LITERAL && b == 0) || (tag == LOAD && a < 4 && b == 0) ||
      (tag >= ADD && tag <= MUL && cast::<u64>(a) < arena.used && cast::<u64>(b) < arena.used)) }
    ensures { !is_variant(result,Result::<Added<const N>,u8>::Err) || payload(result,Result::<Added<const N>,u8>::Err,0) != BAD_NODE || !((tag == LITERAL && b == 0) || (tag == LOAD && a < 4 && b == 0) ||
      (tag >= ADD && tag <= MUL && cast::<u64>(a) < arena.used && cast::<u64>(b) < arena.used)) }
    ensures { !is_variant(result,Result::<Added<const N>,u8>::Err) || payload(result,Result::<Added<const N>,u8>::Err,0) == BAD_ARENA ||
              payload(result,Result::<Added<const N>,u8>::Err,0) == FULL || payload(result,Result::<Added<const N>,u8>::Err,0) == BAD_NODE }
    ensures { !is_variant(result,Result::<Added<const N>,u8>::Ok) || arena.used < N }
    ensures { !is_variant(result,Result::<Added<const N>,u8>::Ok) || (payload(result,Result::<Added<const N>,u8>::Ok,0).arena.used == arena.used+1 &&
       cast::<u64>(payload(result,Result::<Added<const N>,u8>::Ok,0).id.index) == arena.used) }
    ensures { !is_variant(result,Result::<Added<const N>,u8>::Ok) || payload(result,Result::<Added<const N>,u8>::Ok,0).arena.used <= N }
    ensures { !is_variant(result,Result::<Added<const N>,u8>::Ok) || payload(result,Result::<Added<const N>,u8>::Ok,0).arena.nodes[arena.used].tag==tag }
    ensures { !is_variant(result,Result::<Added<const N>,u8>::Ok) || payload(result,Result::<Added<const N>,u8>::Ok,0).arena.nodes[arena.used].a==a }
    ensures { !is_variant(result,Result::<Added<const N>,u8>::Ok) || payload(result,Result::<Added<const N>,u8>::Ok,0).arena.nodes[arena.used].b==b }
    ensures { !is_variant(result,Result::<Added<const N>,u8>::Ok) || (forall k:u64 in 0..N {
      k == arena.used || payload(result,Result::<Added<const N>,u8>::Ok,0).arena.nodes[k].tag == arena.nodes[k].tag
    }) }
    ensures { !is_variant(result,Result::<Added<const N>,u8>::Ok) || (forall k:u64 in 0..N {
      k == arena.used || payload(result,Result::<Added<const N>,u8>::Ok,0).arena.nodes[k].a == arena.nodes[k].a
    }) }
    ensures { !is_variant(result,Result::<Added<const N>,u8>::Ok) || (forall k:u64 in 0..N {
      k == arena.used || payload(result,Result::<Added<const N>,u8>::Ok,0).arena.nodes[k].b == arena.nodes[k].b
    }) }
{
    if arena.used>N {return Result::<Added<const N>,u8>::Err(BAD_ARENA);}
    let mut i:u64=0;
    while i<arena.used
        invariant { i<=arena.used && arena.used<=N }
        invariant { (forall k:u64 in 0..N { k >= i || ((arena.nodes[k].tag == LITERAL && arena.nodes[k].b == 0) ||
         (arena.nodes[k].tag == LOAD && arena.nodes[k].a < 4 && arena.nodes[k].b == 0) ||
         (arena.nodes[k].tag >= ADD && arena.nodes[k].tag <= MUL && cast::<u64>(arena.nodes[k].a) < k && cast::<u64>(arena.nodes[k].b) < k)) }) }
        decreases { arena.used-i }
    {
        if !well_node(arena.nodes[i],i) {return Result::<Added<const N>,u8>::Err(BAD_ARENA);}
        i=i+1;
    }
    if arena.used==N {return Result::<Added<const N>,u8>::Err(FULL);}
    if !((tag == LITERAL && b == 0) || (tag == LOAD && a < 4 && b == 0) ||
      (tag >= ADD && tag <= MUL && cast::<u64>(a) < arena.used && cast::<u64>(b) < arena.used)) {return Result::<Added<const N>,u8>::Err(BAD_NODE);}
    let id=new AstId{index:cast::<u8>(arena.used)};
    let mut next=arena;
    next.nodes[next.used]=new AstNode{tag:tag,a:a,b:b};
    next.used=next.used+1;
    return Result::<Added<const N>,u8>::Ok(new Added<const N>{arena:next,id:id});
}

// IDs are scoped to a particular arena's state; not generative inter-arena
// tokens. No malformed or unallocated record can be returned.
#[verified]
#[total]
pub fn get<const N:u64>(arena:Arena<const N>,id:AstId) -> Option<AstNode>
    requires { N <= 8 }
    ensures { is_variant(result,Option::<AstNode>::Some) == ((arena.used <= N && (forall k:u64 in 0..N { k >= arena.used || ((arena.nodes[k].tag == LITERAL && arena.nodes[k].b == 0) ||
         (arena.nodes[k].tag == LOAD && arena.nodes[k].a < 4 && arena.nodes[k].b == 0) ||
         (arena.nodes[k].tag >= ADD && arena.nodes[k].tag <= MUL && cast::<u64>(arena.nodes[k].a) < k && cast::<u64>(arena.nodes[k].b) < k)) })) && cast::<u64>(id.index) < arena.used) }
    ensures { !is_variant(result,Option::<AstNode>::Some) || payload(result,Option::<AstNode>::Some,0).tag == arena.nodes[cast::<u64>(id.index)].tag }
    ensures { !is_variant(result,Option::<AstNode>::Some) || payload(result,Option::<AstNode>::Some,0).a == arena.nodes[cast::<u64>(id.index)].a }
    ensures { !is_variant(result,Option::<AstNode>::Some) || payload(result,Option::<AstNode>::Some,0).b == arena.nodes[cast::<u64>(id.index)].b }
    ensures { !is_variant(result,Option::<AstNode>::Some) || payload(result,Option::<AstNode>::Some,0).tag<ADD ||
       (cast::<u64>(payload(result,Option::<AstNode>::Some,0).a)<cast::<u64>(id.index) &&
        cast::<u64>(payload(result,Option::<AstNode>::Some,0).b)<cast::<u64>(id.index)) }
{
    if arena.used>N {return Option::<AstNode>::None;}
    let mut i:u64=0;
    while i<arena.used
        invariant { i<=arena.used && arena.used<=N }
        invariant { (forall k:u64 in 0..N { k >= i || ((arena.nodes[k].tag == LITERAL && arena.nodes[k].b == 0) ||
         (arena.nodes[k].tag == LOAD && arena.nodes[k].a < 4 && arena.nodes[k].b == 0) ||
         (arena.nodes[k].tag >= ADD && arena.nodes[k].tag <= MUL && cast::<u64>(arena.nodes[k].a) < k && cast::<u64>(arena.nodes[k].b) < k)) }) }
        decreases { arena.used-i }
    {
        if !well_node(arena.nodes[i],i) {return Option::<AstNode>::None;}
        i=i+1;
    }
    if cast::<u64>(id.index)>=arena.used {return Option::<AstNode>::None;}
    return Option::<AstNode>::Some(arena.nodes[cast::<u64>(id.index)]);
}

// Traversal in dependency order, independent of tree depth. Source parser
// may further require single-use trees for a direct postfix emitter.
#[verified]
#[total]
pub fn next<const N:u64>(arena:Arena<const N>,position:u64) -> Option<AstVisit>
    requires { N <= 8 }
    ensures { is_variant(result,Option::<AstVisit>::Some) == ((arena.used <= N && (forall k:u64 in 0..N { k >= arena.used || ((arena.nodes[k].tag == LITERAL && arena.nodes[k].b == 0) ||
         (arena.nodes[k].tag == LOAD && arena.nodes[k].a < 4 && arena.nodes[k].b == 0) ||
         (arena.nodes[k].tag >= ADD && arena.nodes[k].tag <= MUL && cast::<u64>(arena.nodes[k].a) < k && cast::<u64>(arena.nodes[k].b) < k)) })) && position<arena.used) }
    ensures { !is_variant(result,Option::<AstVisit>::Some) || (cast::<u64>(payload(result,Option::<AstVisit>::Some,0).id.index)==position &&
        payload(result,Option::<AstVisit>::Some,0).next==position+1 && payload(result,Option::<AstVisit>::Some,0).next<=arena.used) }
    ensures { !is_variant(result,Option::<AstVisit>::Some) || payload(result,Option::<AstVisit>::Some,0).node.tag == arena.nodes[position].tag }
    ensures { !is_variant(result,Option::<AstVisit>::Some) || payload(result,Option::<AstVisit>::Some,0).node.a == arena.nodes[position].a }
    ensures { !is_variant(result,Option::<AstVisit>::Some) || payload(result,Option::<AstVisit>::Some,0).node.b == arena.nodes[position].b }
{
    if arena.used>N {return Option::<AstVisit>::None;}
    let mut i:u64=0;
    while i<arena.used
        invariant { i<=arena.used && arena.used<=N }
        invariant { (forall k:u64 in 0..N { k >= i || ((arena.nodes[k].tag == LITERAL && arena.nodes[k].b == 0) ||
         (arena.nodes[k].tag == LOAD && arena.nodes[k].a < 4 && arena.nodes[k].b == 0) ||
         (arena.nodes[k].tag >= ADD && arena.nodes[k].tag <= MUL && cast::<u64>(arena.nodes[k].a) < k && cast::<u64>(arena.nodes[k].b) < k)) }) }
        decreases { arena.used-i }
    {
        if !well_node(arena.nodes[i],i) {return Option::<AstVisit>::None;}
        i=i+1;
    }
    if position>=arena.used {return Option::<AstVisit>::None;}
    return Option::<AstVisit>::Some(new AstVisit{
        id:new AstId{index:cast::<u8>(position)},node:arena.nodes[position],next:position+1});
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

