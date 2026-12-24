const CAP: u64 = 2;
struct Slot { occupied: bool, generation: u16 }
struct Table { slots: [Slot; CAP], adjacent: u64 }
#[verified] #[total]
fn bad(input: Table, index: u64) -> Table
    requires { index == CAP }
{
    let mut next: Table = input;
    next.slots[index] = new Slot { occupied: true, generation: 1 };
    return next;
}
