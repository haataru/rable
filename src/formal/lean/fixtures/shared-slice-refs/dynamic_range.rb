#[verified] #[total]
fn read(r:&[i64],i:u64)->i64
    requires {i < (*r).len()}
    ensures {result == old(*r)[i]}
{
    return (*r)[i];
}

#[verified]
fn main()->i64 ensures {result == 30} {
    let data:[i64;4] = [10,20,30,40];
    let mut lo:u64 = 1;
    let mut hi:u64 = 3;
    let s = &data[lo..hi];
    lo = 0;
    hi = 4;
    return read(s,1);
}
