struct Slot{value:u64}
fn main()->u64 {
    let a:[Slot;1]=[new Slot{value:1}];
    a[0]=new Slot{value:2};
    return a[0].value;
}
