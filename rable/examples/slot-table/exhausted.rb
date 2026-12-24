mod config;
mod types;
mod table;
use crate::config::CAPACITY as CAP;
use crate::config::MAX_GENERATION as MAX_GEN;
use crate::types::Table;
use crate::types::Slot;
use crate::types::Allocation;
use crate::table::allocate;

#[verified]
#[total]
fn main() -> u16
    ensures { result == 65535 }
{
    let exhausted: Slot = new Slot { occupied: false, generation: MAX_GEN, value: 0 };
    let occupied: Slot = new Slot { occupied: true, generation: 7, value: 9 };
    let initial: Table = new Table { slots: [exhausted, occupied, occupied, occupied], tag: 17 };
    let outcome: Allocation = allocate(initial, 42);
    assert(!outcome.accepted);
    assert(outcome.handle.index == CAP);
    assert(!outcome.state.slots[0].occupied);
    assert(outcome.state.slots[1].value == 9);
    return outcome.state.slots[0].generation;
}
