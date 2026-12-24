fn main()->u64 {
    let mut a:[u64;2]=[0,0];
    let view:&mut[u64]=&mut a[0..1];
    for i:u64 in 0..1 {break;}
    a[0]=42;
    return view[0];
}
