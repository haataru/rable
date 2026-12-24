struct Slot { occupied: bool, generation: u16 }
struct Other { occupied: bool, generation: u16 }
struct Table { slots: [Slot; 2] }
#[verified]
fn main() -> i64 {
    let cell: Slot = new Slot { occupied: false, generation: 0 };
    let mut table: Table = new Table { slots: [cell, cell] };
    table.slots[0] = new Other { occupied: true, generation: 1 };
    return 0;
}
