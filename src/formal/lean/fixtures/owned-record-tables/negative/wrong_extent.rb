struct Slot{value:u64}
fn main()->u64 {
    let slots:[Slot;2]=[new Slot{value:42}];
    return slots[0].value;
}
