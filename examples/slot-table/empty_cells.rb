const ZERO: u64 = 0;
struct Slot { occupied: bool, generation: u16 }
struct Table { slots: [Slot; ZERO], tag: bool }
#[verified] #[total]
fn main() -> bool ensures { result } {
    let mut table: Table = new Table { slots: [], tag: true };
    table.slots = [];
    assert(table.slots.len() == ZERO);
    return table.tag;
}
