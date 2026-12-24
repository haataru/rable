fn main()->u64 {
    let mut a:[u64;1]=[0];
    for i:u64 in 0..1 {let r=&mut a;break;}
    (*r)[0]=42;
    return a[0];
}
