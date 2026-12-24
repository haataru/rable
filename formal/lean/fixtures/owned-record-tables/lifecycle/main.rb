mod state;
mod operations;
use crate::state::Table;
use crate::state::Slot;
use crate::operations::claim;
use crate::operations::release;

#[verified]
fn main()->u64 ensures {result==42} {
    let empty:Table=new Table{marker:7,
        slots:[new Slot{occupied:false,generation:0,payload:0},new Slot{occupied:false,generation:0,payload:0}],
        accepted:false};
    let first=claim(empty,0,9);
    assert(first.accepted && first.slots[0].generation==1);
    let full=claim(first,1,11);
    assert(full.accepted && full.slots[0].occupied && full.slots[1].occupied);
    let denied=claim(full,0,99);
    assert(!denied.accepted && denied.slots[0].payload==9);
    let free=release(denied,0,1);
    assert(free.accepted && !free.slots[0].occupied);
    let reuse=claim(free,0,31);
    assert(reuse.accepted && reuse.slots[0].generation==2);
    let stale=release(reuse,0,1);
    assert(!stale.accepted && stale.slots[0].occupied && stale.marker==7);
    assert(first.slots[0].payload==9 && first.slots[0].generation==1);
    return cast::<u64>(stale.slots[0].payload)+cast::<u64>(stale.slots[1].payload);
}
