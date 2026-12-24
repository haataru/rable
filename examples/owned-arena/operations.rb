use crate::config::CAP;
use crate::config::MAX_GEN;
use crate::state::Handle;
use crate::state::Slot;
use crate::state::Arena;
use crate::state::Mutation;
use crate::variants::Option;
use crate::variants::Result;

#[verified]
#[total]
pub fn empty(identity:u16) -> Arena<const CAP>
    ensures { result.identity == identity }
    ensures { forall k:u64 in 0..CAP {
        !result.slots[k].live && !result.slots[k].initialized &&
        result.slots[k].generation == 0 && result.slots[k].value == 0
    } }
{
    let cell:Slot = new Slot { live:false, initialized:false, generation:0, value:0 };
    return new Arena<const CAP> { identity:identity, slots:[cell,cell] };
}

// Allocation is pure first-fit selection. Reserve independently checks the
// selected handle against the supplied current state before changing it.
#[verified]
#[total]
pub fn allocate(a:Arena<const CAP>) -> Result<Handle,bool>
    ensures { !is_variant(result,Result::<Handle,bool>::Ok) ||
        (payload(result,Result::<Handle,bool>::Ok,0).arena_id == old(a).identity &&
         payload(result,Result::<Handle,bool>::Ok,0).index < CAP &&
         !old(a).slots[payload(result,Result::<Handle,bool>::Ok,0).index].live &&
         old(a).slots[payload(result,Result::<Handle,bool>::Ok,0).index].generation < MAX_GEN &&
         payload(result,Result::<Handle,bool>::Ok,0).generation ==
             old(a).slots[payload(result,Result::<Handle,bool>::Ok,0).index].generation + 1) }
    ensures { !is_variant(result,Result::<Handle,bool>::Ok) ||
        (forall k:u64 in 0..CAP {
            k >= payload(result,Result::<Handle,bool>::Ok,0).index ||
            old(a).slots[k].live || old(a).slots[k].generation == MAX_GEN
        }) }
    ensures { !is_variant(result,Result::<Handle,bool>::Err) ||
        (payload(result,Result::<Handle,bool>::Err,0) &&
         (forall k:u64 in 0..CAP {
            old(a).slots[k].live || old(a).slots[k].generation == MAX_GEN
         })) }
{
    let mut i:u64 = 0;
    while i < CAP
        invariant { i <= CAP }
        invariant { forall k:u64 in 0..CAP {
            k >= i || a.slots[k].live || a.slots[k].generation == MAX_GEN
        } }
        decreases { CAP - i }
    {
        let cell:Slot = a.slots[i];
        if !cell.live && cell.generation < MAX_GEN {
            return Result::<Handle,bool>::Ok(new Handle {
                arena_id:a.identity,index:i,generation:cell.generation + 1
            });
        }
        i = i + 1;
    }
    return Result::<Handle,bool>::Err(true);
}

#[verified]
#[total]
pub fn reserve(a:Arena<const CAP>, h:Handle) -> Mutation
    ensures { result.state.identity == old(a).identity }
    ensures { result.accepted ==
        (h.arena_id == old(a).identity && h.index < CAP &&
         !old(a).slots[h.index].live && old(a).slots[h.index].generation < MAX_GEN &&
         h.generation == old(a).slots[h.index].generation + 1) }
    ensures { !result.accepted ||
        (result.state.slots[h.index].live && !result.state.slots[h.index].initialized &&
         result.state.slots[h.index].generation == h.generation && result.state.slots[h.index].value == 0) }
    ensures { forall k:u64 in 0..CAP {
        (result.accepted && k == h.index) ||
        (result.state.slots[k].live == old(a).slots[k].live &&
         result.state.slots[k].initialized == old(a).slots[k].initialized &&
         result.state.slots[k].generation == old(a).slots[k].generation &&
         result.state.slots[k].value == old(a).slots[k].value)
    } }
{
    if h.arena_id != a.identity || h.index >= CAP {
        return new Mutation { state:a,accepted:false };
    }
    let previous:Slot = a.slots[h.index];
    if previous.live || previous.generation == MAX_GEN {
        return new Mutation { state:a,accepted:false };
    }
    if h.generation != previous.generation + 1 {
        return new Mutation { state:a,accepted:false };
    }
    let mut next:Arena<const CAP> = a;
    next.slots[h.index] = new Slot { live:true,initialized:false,generation:h.generation,value:0 };
    return new Mutation { state:next,accepted:true };
}

#[verified]
#[total]
pub fn write(a:Arena<const CAP>, h:Handle, value:u16) -> Mutation
    ensures { result.state.identity == old(a).identity }
    ensures { result.accepted ==
        (h.arena_id == old(a).identity && h.index < CAP &&
         old(a).slots[h.index].live && old(a).slots[h.index].generation == h.generation) }
    ensures { !result.accepted ||
        (result.state.slots[h.index].live && result.state.slots[h.index].initialized &&
         result.state.slots[h.index].generation == h.generation && result.state.slots[h.index].value == value) }
    ensures { forall k:u64 in 0..CAP {
        (result.accepted && k == h.index) ||
        (result.state.slots[k].live == old(a).slots[k].live &&
         result.state.slots[k].initialized == old(a).slots[k].initialized &&
         result.state.slots[k].generation == old(a).slots[k].generation &&
         result.state.slots[k].value == old(a).slots[k].value)
    } }
{
    if h.arena_id != a.identity || h.index >= CAP {
        return new Mutation { state:a,accepted:false };
    }
    let cell:Slot = a.slots[h.index];
    if !cell.live || cell.generation != h.generation {
        return new Mutation { state:a,accepted:false };
    }
    let mut next:Arena<const CAP> = a;
    next.slots[h.index] = new Slot { live:true,initialized:true,generation:h.generation,value:value };
    return new Mutation { state:next,accepted:true };
}

#[verified]
#[total]
pub fn read(a:Arena<const CAP>, h:Handle) -> Option<u16>
    ensures { is_variant(result,Option::<u16>::Some) ==
        (h.arena_id == old(a).identity && h.index < CAP &&
         old(a).slots[h.index].live && old(a).slots[h.index].initialized &&
         old(a).slots[h.index].generation == h.generation) }
    ensures { !is_variant(result,Option::<u16>::Some) ||
        payload(result,Option::<u16>::Some,0) == old(a).slots[h.index].value }
{
    if h.arena_id != a.identity || h.index >= CAP { return Option::<u16>::None; }
    let cell:Slot = a.slots[h.index];
    if !cell.live || !cell.initialized || cell.generation != h.generation {
        return Option::<u16>::None;
    }
    return Option::<u16>::Some(cell.value);
}

#[verified]
#[total]
pub fn release(a:Arena<const CAP>, h:Handle) -> Mutation
    ensures { result.state.identity == old(a).identity }
    ensures { result.accepted ==
        (h.arena_id == old(a).identity && h.index < CAP &&
         old(a).slots[h.index].live && old(a).slots[h.index].generation == h.generation) }
    ensures { !result.accepted ||
        (!result.state.slots[h.index].live && !result.state.slots[h.index].initialized &&
         result.state.slots[h.index].generation == h.generation && result.state.slots[h.index].value == 0) }
    ensures { forall k:u64 in 0..CAP {
        (result.accepted && k == h.index) ||
        (result.state.slots[k].live == old(a).slots[k].live &&
         result.state.slots[k].initialized == old(a).slots[k].initialized &&
         result.state.slots[k].generation == old(a).slots[k].generation &&
         result.state.slots[k].value == old(a).slots[k].value)
    } }
{
    if h.arena_id != a.identity || h.index >= CAP {
        return new Mutation { state:a,accepted:false };
    }
    let cell:Slot = a.slots[h.index];
    if !cell.live || cell.generation != h.generation {
        return new Mutation { state:a,accepted:false };
    }
    let mut next:Arena<const CAP> = a;
    next.slots[h.index] = new Slot { live:false,initialized:false,generation:h.generation,value:0 };
    return new Mutation { state:next,accepted:true };
}
