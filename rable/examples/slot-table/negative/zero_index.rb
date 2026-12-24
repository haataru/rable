const ZERO: u64 = 0;
struct Slot { occupied: bool, generation: u16 }
struct Table { slots: [Slot; ZERO], tag: bool }
#[verified]
fn main() -> i64 {
    let mut table: Table = new Table { slots: [], tag: true };
    table.slots[0] = new Slot { occupied: true, generation: 1 };
    return 0;
}
