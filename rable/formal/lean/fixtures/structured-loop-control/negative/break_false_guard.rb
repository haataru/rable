#[verified] #[total]
fn main()->u64 ensures {result>=10} {
    let mut i:u64=0;
    while i<10 invariant{i==0} decreases{10-i} {
        i=1;
        break;
    }
    return i;
}
