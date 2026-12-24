use crate::config::CAPACITY as CAP;
use crate::config::MAX_GENERATION as MAX_GEN;
use crate::config::TABLE_TAG as TAG;
use crate::types::Slot;
use crate::types::Handle;
use crate::types::Table;
use crate::types::Allocation;
use crate::types::Release;
use crate::types::Lookup;

#[verified]
#[total]
pub fn empty() -> Table
    ensures { result.tag == TAG }
    ensures { forall k: u64 in 0..CAP {
        !result.slots[k].occupied && result.slots[k].generation == 0 && result.slots[k].value == 0
    } }
{
    let cell: Slot = new Slot { occupied: false, generation: 0, value: 0 };
    return new Table { slots: [cell, cell, cell, cell], tag: TAG };
}

// An exhausted generation is not reusable, even when the slot is free.
// Return CAP as an out-of-band sentinel, never as a physical index.
#[verified]
#[total]
fn first_available(table: Table) -> u64
    ensures { result <= CAP }
    ensures { result == CAP ||
        (!old(table).slots[result].occupied && old(table).slots[result].generation < MAX_GEN)
    }
    ensures { forall k: u64 in 0..CAP {
        k >= result || old(table).slots[k].occupied || old(table).slots[k].generation == MAX_GEN
    } }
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
            return i;
        }
        i = i + 1;
    }
    return CAP;
}

#[verified]
#[total]
pub fn allocate(table: Table, value: u16) -> Allocation
    ensures { result.state.tag == old(table).tag }
    ensures { !result.accepted || result.handle.index < CAP }
    ensures { result.accepted || result.handle.index == CAP }
    ensures { result.accepted || result.handle.generation == 0 }
    ensures { !result.accepted ||
        (!old(table).slots[result.handle.index].occupied &&
         old(table).slots[result.handle.index].generation < MAX_GEN &&
         result.handle.generation == old(table).slots[result.handle.index].generation + 1)
    }
    ensures { !result.accepted ||
        (result.state.slots[result.handle.index].occupied &&
         result.state.slots[result.handle.index].generation == result.handle.generation &&
         result.state.slots[result.handle.index].value == value)
    }
    ensures { forall k: u64 in 0..CAP {
        (result.accepted && k == result.handle.index) ||
        (result.state.slots[k].occupied == old(table).slots[k].occupied &&
         result.state.slots[k].generation == old(table).slots[k].generation &&
         result.state.slots[k].value == old(table).slots[k].value)
    } }
    ensures { forall k: u64 in 0..CAP {
        k >= result.handle.index || old(table).slots[k].occupied || old(table).slots[k].generation == MAX_GEN
    } }
{
    let i: u64 = first_available(table);
    if i == CAP {
        return new Allocation {
            state: table,
            handle: new Handle { index: CAP, generation: 0 },
            accepted: false
        };
    }
    let previous: Slot = table.slots[i];
    let generation: u16 = previous.generation + 1;
    let mut next: Table = table;
    // Whole indexed record assignment; no partial dynamic field place.
    next.slots[i] = new Slot { occupied: true, generation: generation, value: value };
    return new Allocation {
        state: next,
        handle: new Handle { index: i, generation: generation },
        accepted: true
    };
}

#[verified]
#[total]
pub fn release(table: Table, handle: Handle) -> Release
    ensures { result.state.tag == old(table).tag }
    ensures { result.released ==
        (handle.index < CAP && old(table).slots[handle.index].occupied &&
         old(table).slots[handle.index].generation == handle.generation)
    }
    ensures { !result.released ||
        (!result.state.slots[handle.index].occupied &&
         result.state.slots[handle.index].generation == old(table).slots[handle.index].generation &&
         result.state.slots[handle.index].value == 0)
    }
    ensures { forall k: u64 in 0..CAP {
        (result.released && k == handle.index) ||
        (result.state.slots[k].occupied == old(table).slots[k].occupied &&
         result.state.slots[k].generation == old(table).slots[k].generation &&
         result.state.slots[k].value == old(table).slots[k].value)
    } }
{
    if handle.index >= CAP {
        return new Release { state: table, released: false };
    }
    let current: Slot = table.slots[handle.index];
    if !current.occupied || current.generation != handle.generation {
        return new Release { state: table, released: false };
    }
    let mut next: Table = table;
    next.slots[handle.index] = new Slot {
        occupied: false,
        generation: current.generation,
        value: 0
    };
    return new Release { state: next, released: true };
}

#[verified]
#[total]
pub fn lookup(table: Table, handle: Handle) -> Lookup
    ensures { result.present ==
        (handle.index < CAP && old(table).slots[handle.index].occupied &&
         old(table).slots[handle.index].generation == handle.generation)
    }
    ensures { !result.present || result.value == old(table).slots[handle.index].value }
    ensures { result.present || result.value == 0 }
{
    if handle.index >= CAP {
        return new Lookup { value: 0, present: false };
    }
    let current: Slot = table.slots[handle.index];
    if !current.occupied || current.generation != handle.generation {
        return new Lookup { value: 0, present: false };
    }
    return new Lookup { value: current.value, present: true };
}
