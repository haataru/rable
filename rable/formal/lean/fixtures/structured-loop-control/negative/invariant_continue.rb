#[verified] #[total]
fn main()->u64 {
    let mut i:u64=0;
    let mut n:u64=0;
    while i<2 invariant{i==n && i<=2} decreases{2-i} {
        i=i+1;
        if i==1 {continue;}
        n=n+1;
    }
    return n;
}
