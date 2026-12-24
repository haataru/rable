#[verified]
fn f(n:u64)->u64 requires {n==3} {
    let mut a:[u64;2]=[1,2];
    for i:u64 in 0..n {a[i]=0;}
    return a[0];
}
fn main()->u64{return 0;}
