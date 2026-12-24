struct Slot { occupied: bool, generation: u16, value: u16 }
struct Table { slots: [Slot; 2] }
#[verified] #[total]
fn bad(input: Table) -> Table
    requires { input.slots[1].generation == 7 }
    ensures { result.slots[1].generation == old(input).slots[1].generation }
{
    let mut next: Table = input;
    next.slots[1] = new Slot { occupied: true, generation: 8, value: 0 };
    return next;
}
