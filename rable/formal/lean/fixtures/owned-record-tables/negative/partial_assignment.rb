struct Slot{value:u64}
fn main()->u64 {
    let mut slots:[Slot;1]=[new Slot{value:1}];
    slots[0].value=2;
    return slots[0].value;
}
