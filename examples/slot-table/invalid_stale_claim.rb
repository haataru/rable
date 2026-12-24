mod config;
mod types;
mod table;
use crate::types::Table;
use crate::types::Slot;
use crate::types::Handle;
use crate::types::Release;
use crate::table::release;
#[verified]
fn main() -> bool ensures { result } {
    let occupied: Slot = new Slot { occupied: true, generation: 2, value: 42 };
    let initial: Table = new Table { slots: [occupied, occupied, occupied, occupied], tag: 17 };
    let stale: Handle = new Handle { index: 0, generation: 1 };
    let result_value: Release = release(initial, stale);
    return result_value.released;
}
