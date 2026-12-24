const CAP: u64 = 2;
struct Slot { occupied: bool, generation: u16 }
struct Table { slots: [Slot; CAP] }
#[verified]
fn main() -> i64 {
    let cell: Slot = new Slot { occupied: false, generation: 0 };
    let mut table: Table = new Table { slots: [cell, cell] };
    table.slots[1].occupied = true;
    return 0;
}
