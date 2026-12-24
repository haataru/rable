enum Reply{Ready([u64;31])}
#[total]
fn pass(r:Reply)->Reply{return r;}
fn main()->u64 {return 0;}
