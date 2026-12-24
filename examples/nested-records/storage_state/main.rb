mod types;
mod transition;

use crate::types::PageAddress;
use crate::types::Stamp;
use crate::types::PageMeta;
use crate::types::PageCounters;
use crate::types::PageState;
use crate::transition::commit;
use crate::transition::address_of;

// A full-domain external scalar entry constructs private typed state. A
// rejected logical size returns 0, not an inaccessible precondition.
#[verified]
#[total]
fn inspect(used: u32) -> u64
    ensures { used <= 4096 || result == 0 }
    ensures { used > 4096 || result == cast::<u64>(used) + 1 }
{
    if used > 4096 {
        return 0;
    }
    let initial: PageState = new PageState {
        counters: new PageCounters { writes: 0, retries: 3, dirty: false },
        active: true,
        meta: new PageMeta {
            used: 0,
            address: new PageAddress { slot: 9, page: 123 },
            stamp: new Stamp<u64> { valid: false, generation: 0 }
        }
    };
    let before: PageState = initial;
    let mut after: PageState = initial;
    after = commit(after, used);

    // Updating an independently returned value cannot mutate either
    // earlier deep snapshot, including the nested generic stamp.
    assert(before.meta.used == 0);
    assert(before.meta.stamp.generation == 0);
    assert(!before.meta.stamp.valid);
    assert(initial.counters.writes == 0);
    assert(!initial.counters.dirty);
    assert(initial.counters.retries == 3);
    assert(after.meta.used == used);
    assert(after.meta.stamp.generation == 1);
    assert(after.meta.stamp.valid);
    assert(after.active);
    assert(after.counters.dirty);
    assert(after.counters.writes == 1);
    assert(after.counters.retries == 3);
    let where_at: PageAddress = address_of(after);
    assert(where_at.page == 123);
    assert(where_at.slot == 9);
    return cast::<u64>(after.meta.used) + after.meta.stamp.generation;
}

#[verified]
#[total]
fn main() -> u64
    ensures { result == 42 }
{
    return inspect(41);
}
