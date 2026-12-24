use crate::config::CAP;
use crate::config::MAX_GEN;
use crate::state::Slot;
use crate::state::Handle;
use crate::state::Table;
use crate::variants::Option;
use crate::variants::Result;

#[verified]
#[total]
pub fn empty() -> Table
    ensures { result.tag == 17 }
    ensures { forall k: u64 in 0..CAP {
        !result.slots[k].occupied && result.slots[k].generation == 0 && result.slots[k].value == 0
    } }
{
    let cell: Slot = new Slot { occupied: false, generation: 0, value: 0 };
    return new Table { slots: [cell, cell], tag: 17 };
}

// Pure selection of the next generation; no addresses or mutable aliases.
#[verified]
#[total]
pub fn allocate(table: Table) -> Result<Handle,bool>
    ensures { !is_variant(result,Result::<Handle,bool>::Ok) ||
        (payload(result,Result::<Handle,bool>::Ok,0).index < CAP &&
         !old(table).slots[payload(result,Result::<Handle,bool>::Ok,0).index].occupied &&
         old(table).slots[payload(result,Result::<Handle,bool>::Ok,0).index].generation < MAX_GEN &&
         payload(result,Result::<Handle,bool>::Ok,0).generation ==
             old(table).slots[payload(result,Result::<Handle,bool>::Ok,0).index].generation + 1) }
    ensures { !is_variant(result,Result::<Handle,bool>::Ok) ||
        (forall k: u64 in 0..CAP {
            k >= payload(result,Result::<Handle,bool>::Ok,0).index ||
            old(table).slots[k].occupied || old(table).slots[k].generation == MAX_GEN
        }) }
    ensures { !is_variant(result,Result::<Handle,bool>::Err) ||
        (payload(result,Result::<Handle,bool>::Err,0) &&
         (forall k: u64 in 0..CAP {
            old(table).slots[k].occupied || old(table).slots[k].generation == MAX_GEN
         })) }
{
    let mut i: u64 = 0;
    while i < CAP
        invariant { i <= CAP }
        invariant { forall k: u64 in 0..CAP {
             k >= i || table.slots[k].occupied || table.slots[k].generation == MAX_GEN
        } }
        decreases { CAP - i }
    {
        let candidate: Slot = table.slots[i];
        if !candidate.occupied && candidate.generation < MAX_GEN {
            return Result::<Handle,bool>::Ok(new Handle { index: i, generation: candidate.generation + 1 });
        }
        i = i + 1;
    }
    return Result::<Handle,bool>::Err(true);
}

// Caller must commit against the same available slot generation. Returns
// a new owned table, with a precise frame for every other cell and tag.
#[verified]
#[total]
pub fn commit(table: Table, handle: Handle, value: u16) -> Table
    requires { handle.index < CAP && !table.slots[handle.index].occupied &&
        table.slots[handle.index].generation < MAX_GEN &&
        handle.generation == table.slots[handle.index].generation + 1 }
    ensures { result.tag == old(table).tag }
    ensures { result.slots[handle.index].occupied &&
        result.slots[handle.index].generation == handle.generation &&
        result.slots[handle.index].value == value }
    ensures { forall k: u64 in 0..CAP {
        k == handle.index ||
        (result.slots[k].occupied == old(table).slots[k].occupied &&
        result.slots[k].generation == old(table).slots[k].generation &&
        result.slots[k].value == old(table).slots[k].value)
    } }
{
    let mut next: Table = table;
    next.slots[handle.index] = new Slot { occupied: true, generation: handle.generation, value: value };
    return next;
}

#[verified]
#[total]
pub fn release(table: Table, handle: Handle) -> Table
    requires { handle.index < CAP && table.slots[handle.index].occupied &&
        table.slots[handle.index].generation == handle.generation }
    ensures { result.tag == old(table).tag }
    ensures { !result.slots[handle.index].occupied &&
        result.slots[handle.index].generation == handle.generation &&
        result.slots[handle.index].value == 0 }
    ensures { forall k: u64 in 0..CAP {
        k == handle.index ||
        (result.slots[k].occupied == old(table).slots[k].occupied &&
        result.slots[k].generation == old(table).slots[k].generation &&
        result.slots[k].value == old(table).slots[k].value)
    } }
{
    let mut next: Table = table;
    next.slots[handle.index] = new Slot { occupied: false, generation: handle.generation, value: 0 };
    return next;
}

#[verified]
#[total]
pub fn lookup(table: Table, handle: Handle) -> Option<Slot>
    ensures { is_variant(result,Option::<Slot>::Some) ==
        (handle.index < CAP && old(table).slots[handle.index].occupied &&
         old(table).slots[handle.index].generation == handle.generation) }
    ensures { !is_variant(result,Option::<Slot>::Some) ||
        (payload(result,Option::<Slot>::Some,0).occupied &&
         payload(result,Option::<Slot>::Some,0).generation == handle.generation &&
         payload(result,Option::<Slot>::Some,0).value == old(table).slots[handle.index].value) }
{
    if handle.index >= CAP { return Option::<Slot>::None; }
    let slot: Slot = table.slots[handle.index];
    if !slot.occupied || slot.generation != handle.generation { return Option::<Slot>::None; }
    return Option::<Slot>::Some(slot);
}

#[verified]
#[total]
pub fn snapshot(table: Table) -> Option<[Slot;CAP]>
    ensures { is_variant(result,Option::<[Slot;CAP]>::Some) }
    ensures { forall k: u64 in 0..CAP {
        payload(result,Option::<[Slot;CAP]>::Some,0)[k].occupied == old(table).slots[k].occupied &&
        payload(result,Option::<[Slot;CAP]>::Some,0)[k].generation == old(table).slots[k].generation &&
        payload(result,Option::<[Slot;CAP]>::Some,0)[k].value == old(table).slots[k].value
    } }
{
    return Option::<[Slot;CAP]>::Some(table.slots);
}
