use crate::config::CAPACITY as CAP;
use crate::config::TABLE_TAG as TAG;
use crate::types::Table;
use crate::types::Handle;
use crate::types::Allocation;
use crate::types::Release;
use crate::types::Lookup;
use crate::types::Filled;
use crate::table::empty;
use crate::table::allocate;
use crate::table::release;
use crate::table::lookup;

// A complete first-fit allocation trace, including full-table rejection.
#[verified]
#[total]
pub fn fill(first: u16) -> Filled
    ensures { result.first.index == 0 && result.first.generation == 1 }
    ensures { result.state.tag == TAG }
    ensures { forall k: u64 in 0..CAP { result.state.slots[k].occupied && result.state.slots[k].generation == 1 } }
    ensures { result.state.slots[0].value == first }
    ensures { result.state.slots[1].value == 20 }
    ensures { result.state.slots[2].value == 30 }
    ensures { result.state.slots[3].value == 40 }
{
    let initial: Table = empty();
    let a: Allocation = allocate(initial, first);
    assert(a.accepted);
    assert(a.handle.index == 0);
    let b: Allocation = allocate(a.state, 20);
    assert(b.accepted);
    assert(b.handle.index == 1);
    let c: Allocation = allocate(b.state, 30);
    assert(c.accepted);
    assert(c.handle.index == 2);
    let d: Allocation = allocate(c.state, 40);
    assert(d.accepted);
    assert(d.handle.index == 3);
    let rejected: Allocation = allocate(d.state, 99);
    assert(!rejected.accepted);
    assert(rejected.handle.index == CAP);
    return new Filled { state: rejected.state, first: a.handle };
}

// Reuse the first released slot, reject the old generation, and observe
// the previous owned snapshot independently. No raw address is exposed.
#[verified]
#[total]
pub fn recycle(filled: Filled) -> u16
    requires { filled.first.index == 0 && filled.first.generation == 1 }
    requires { forall k: u64 in 0..CAP { filled.state.slots[k].occupied && filled.state.slots[k].generation == 1 } }
    ensures { result == old(filled).state.slots[0].value }
{
    let snapshot: Table = filled.state;
    let removed: Release = release(filled.state, filled.first);
    assert(removed.released);
    assert(!removed.state.slots[0].occupied);
    assert(removed.state.slots[0].generation == 1);
    let next: Allocation = allocate(removed.state, 99);
    assert(next.accepted);
    assert(next.handle.index == 0);
    assert(next.handle.generation == 2);
    let stale: Lookup = lookup(next.state, filled.first);
    assert(!stale.present);
    let rejected: Release = release(next.state, filled.first);
    assert(!rejected.released);
    let valid: Lookup = lookup(rejected.state, next.handle);
    assert(valid.present);
    assert(valid.value == 99);
    let invalid_handle: Handle = new Handle { index: CAP, generation: 0 };
    let invalid: Release = release(rejected.state, invalid_handle);
    assert(!invalid.released);
    let old_read: Lookup = lookup(snapshot, filled.first);
    assert(old_read.present);

    let released: Release = release(invalid.state, next.handle);
    assert(released.released);
    let repeated: Release = release(released.state, next.handle);
    assert(!repeated.released);
    assert(repeated.state.slots[0].generation == 2);
    return old_read.value;
}
