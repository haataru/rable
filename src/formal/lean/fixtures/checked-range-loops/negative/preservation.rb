#[verified]
fn main()->u64 {
    let mut n:u64=0;
    for i:u64 in 0..2 invariant {n==0} {n=n+1;}
    return n;
}
