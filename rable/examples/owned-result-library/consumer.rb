use crate::config::CAP;
use crate::state::Slot;
use crate::state::Handle;
use crate::state::Table;
use crate::variants::Option;
use crate::variants::Result;
use crate::operations::empty;
use crate::operations::allocate;
use crate::operations::commit;
use crate::operations::release;
use crate::operations::lookup;
use crate::operations::snapshot;

#[verified]
#[total]
pub fn exercise(first: u16) -> u64
    ensures { result == cast::<u64>(first) + 41 }
{
    let initial: Table = empty();
    let a: Result<Handle,bool> = allocate(initial);
    assert(is_variant(a,Result::<Handle,bool>::Ok));
    let h: Handle = payload(a,Result::<Handle,bool>::Ok,0);
    assert(h.index == 0 && h.generation == 1);
    let next: Table = commit(initial,h,first);
    let b: Result<Handle,bool> = allocate(next);
    assert(is_variant(b,Result::<Handle,bool>::Ok));
    let h2: Handle = payload(b,Result::<Handle,bool>::Ok,0);
    assert(h2.index == 1 && h2.generation == 1);
    let full: Table = commit(next,h2,20);
    let rejected: Result<Handle,bool> = allocate(full);
    assert(is_variant(rejected,Result::<Handle,bool>::Err));
    assert(payload(rejected,Result::<Handle,bool>::Err,0));
    let saved: Option<Slot> = lookup(full,h);
    let saved_array: Option<[Slot;CAP]> = snapshot(full);
    let free: Table = release(full,h);
    let c: Result<Handle,bool> = allocate(free);
    assert(is_variant(c,Result::<Handle,bool>::Ok));
    let h3: Handle = payload(c,Result::<Handle,bool>::Ok,0);
    assert(h3.index == 0 && h3.generation == 2);
    let reused: Table = commit(free,h3,99);
    assert(reused.tag == 17 && reused.slots[1].value == 20);
    assert(is_variant(lookup(reused,h),Option::<Slot>::None));
    let live: Option<Slot> = lookup(reused,h3);
    assert(is_variant(live,Option::<Slot>::Some));
    assert(payload(live,Option::<Slot>::Some,0).value == 99);
    assert(is_variant(saved_array,Option::<[Slot;CAP]>::Some));
    assert(payload(saved_array,Option::<[Slot;CAP]>::Some,0)[0].value == first);
    assert(is_variant(saved,Option::<Slot>::Some));
    match saved {
        Option::<Slot>::None => { return 0; },
        Option::<Slot>::Some(cell) => { return cast::<u64>(cell.value) + 41; },
    }
}
