struct Slot{value:u64}
#[verified] #[total] fn changed(a:[Slot;2])->[Slot;2]
    ensures {result[0].value==old(a)[0].value}
{
    let mut copy=a;
    copy[0]=new Slot{value:99};
    return copy;
}
fn main()->u64 {return 0;}
