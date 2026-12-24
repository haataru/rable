#[verified]
fn main()->u64 ensures {result==0} {
    let mut n:u64=0;
    for i:u64 in 0..3 invariant{n==0} {n=1;break;}
    return n;
}
