struct Slot { occupied: bool, generation: u16 }
struct Table { slots: [Slot; 2], tag: u16 }

#[verified] #[total]
fn rhs(scratch: &mut [u64; 1]) -> Slot
    requires { (*scratch)[0] == 0 }
    ensures { (*scratch)[0] == 1 }
    ensures { result.occupied && result.generation == 42 }
{
    (*scratch)[0] = 1;
    return new Slot { occupied: true, generation: 42 };
}
#[verified] #[total]
fn index(scratch: &mut [u64; 1]) -> u64
    requires { (*scratch)[0] == 1 }
    ensures { (*scratch)[0] == 2 }
    ensures { result == 1 }
{
    (*scratch)[0] = 2;
    return 1;
}
#[verified] #[total]
fn main() -> u16 ensures { result == 42 } {
    let a: Slot = new Slot { occupied: false, generation: 7 };
    let b: Slot = new Slot { occupied: false, generation: 8 };
    let mut table: Table = new Table { slots: [a, b], tag: 9 };
    let prior: Slot = table.slots[1];
    let mut scratch: [u64; 1] = [0];
    table.slots[index(&mut scratch)] = rhs(&mut scratch);
    assert(scratch[0] == 2);
    assert(table.slots[0].generation == 7);
    assert(table.slots[1].occupied);
    assert(prior.generation == 8);
    assert(!prior.occupied);
    assert(table.tag == 9);
    return table.slots[1].generation;
}
