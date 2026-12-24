mod types;
mod mutable_transition;

use crate::types::PageAddress;
use crate::types::Stamp;
use crate::types::PageMeta;
use crate::types::PageCounters;
use crate::types::PageState as State;
use crate::mutable_transition::next_stamp;
use crate::mutable_transition::advance_batch;

#[verified]
#[total]
fn inspect(count: u32) -> u64
    ensures { count <= 4 || result == 0 }
    ensures { count > 4 || result == 41 + cast::<u64>(count) }
{
    if count > 4 {
        return 0;
    }
    let initial: State = new State {
        meta: new PageMeta {
            address: new PageAddress { page: 123, slot: 9 },
            used: 128,
            stamp: new Stamp<u64> { generation: 40, valid: false }
        },
        counters: new PageCounters { writes: 7, retries: 3, dirty: false },
        active: true
    };
    let before: State = initial;
    let mut updated: State = initial;
    let mut counter: [u64; 1] = [40];
    updated.meta.used = 256;
    updated.meta.address.slot = 12;

    // Evaluate the RHS call (which mutates a separate scalar-array owner)
    // before replacing just this nested subrecord.
    updated.meta.stamp = next_stamp(&mut counter);
    assert(counter[0] == 41);
    assert(updated.meta.stamp.generation == 41);
    assert(updated.meta.stamp.valid);
    assert(updated.meta.address.page == 123);
    assert(updated.meta.address.slot == 12);
    assert(updated.meta.used == 256);
    updated = advance_batch(updated, count);

    // Prior owned copies and all unselected fields remain unchanged.
    assert(before.meta.stamp.generation == 40);
    assert(!before.meta.stamp.valid);
    assert(before.meta.address.slot == 9);
    assert(before.meta.used == 128);
    assert(initial.counters.writes == 7);
    assert(!initial.counters.dirty);
    assert(updated.meta.address.page == 123);
    assert(updated.meta.address.slot == 12);
    assert(updated.meta.used == 256);
    assert(updated.counters.retries == 3);
    assert(updated.counters.writes == 7 + count);
    assert(updated.counters.dirty == (count > 0));
    assert(updated.active);
    return updated.meta.stamp.generation;
}

#[verified]
#[total]
fn main() -> u64
    ensures { result == 42 }
{
    return inspect(1);
}
