struct Slot{value:u64}
fn main()->u64 {
    let mut a:[Slot;1]=[new Slot{value:1}];
    let r=&a;
    a[0]=new Slot{value:2};
    return (*r)[0].value;
}
