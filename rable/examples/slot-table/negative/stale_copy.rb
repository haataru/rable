struct Slot { occupied: bool, generation: u16 }
struct Table { slots: [Slot; 2] }
#[verified]
fn main() -> u16
    ensures { result == 2 }
{
    let cell: Slot = new Slot { occupied: false, generation: 1 };
    let mut table: Table = new Table { slots: [cell, cell] };
    let before: Slot = table.slots[0];
    table.slots[0] = new Slot { occupied: true, generation: 2 };
    return before.generation;
}
