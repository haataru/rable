#[verified] #[total]
fn bad(r:&mut [i64],i:u64)
    requires {(*r).len() == 2 && i == 2}
{
    (*r)[i] = 7;
    return;
}

#[verified]
fn main()->i64 {
    let mut data:[i64;4] = [10,20,30,40];
    bad(&mut data[1..3],2);
    return data[3];
}
