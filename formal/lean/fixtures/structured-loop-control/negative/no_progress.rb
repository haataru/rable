#[verified] #[total]
fn main()->u64 {
    let i:u64=0;
    while i<1 invariant{i==0} decreases{1-i} {continue;}
    return 0;
}
