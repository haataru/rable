struct Slot{value:u64}
fn main()->u64 {
    let a:[Slot;1]=[new Slot{value:1}];
    let r=&a;
    return (*r)[0].value;
}
