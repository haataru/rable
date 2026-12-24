mod config;
mod variants;
mod state;
mod operations;
use crate::config::CAP;
use crate::state::Slot;
use crate::state::Arena;
use crate::state::Handle;
use crate::state::Mutation;
use crate::variants::Result;
use crate::variants::Option;
use crate::operations::allocate;
use crate::operations::reserve;
use crate::operations::release;
use crate::operations::write;
use crate::operations::read;

#[verified]
#[total]
fn main() -> u16
    ensures { result == 65535 }
{
    let last:Slot = new Slot { live:false,initialized:false,generation:65534,value:0 };
    let exhausted:Slot = new Slot { live:false,initialized:false,generation:65535,value:0 };
    let state:Arena<const CAP> = new Arena<const 2> { identity:9,slots:[last,exhausted] };
    let a:Result<Handle,bool> = allocate(state);
    assert(is_variant(a,Result::<Handle,bool>::Ok));
    let h:Handle = payload(a,Result::<Handle,bool>::Ok,0);
    assert(h.generation == 65535 && h.index == 0 && h.arena_id == 9);
    let reserved:Mutation = reserve(state,h);
    assert(reserved.accepted);
    assert(is_variant(read(reserved.state,h),Option::<u16>::None));
    let w:Mutation = write(reserved.state,h,65535);
    assert(w.accepted);
    let saved:Option<u16> = read(w.state,h);
    let free:Mutation = release(w.state,h);
    assert(free.accepted);
    let none:Result<Handle,bool> = allocate(free.state);
    assert(is_variant(none,Result::<Handle,bool>::Err));
    let wrapped:Handle = new Handle { arena_id:9,index:0,generation:0 };
    let bad:Mutation = reserve(free.state,wrapped);
    assert(!bad.accepted);
    assert(bad.state.slots[0].generation == 65535 && bad.state.slots[1].generation == 65535);
    assert(!bad.state.slots[0].live && !bad.state.slots[0].initialized);
    assert(is_variant(read(bad.state,h),Option::<u16>::None));
    return payload(saved,Option::<u16>::Some,0);
}
