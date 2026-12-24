#[verified] #[total]
fn bad(r:&mut [i64])
    requires {(*r).len() == 1 && (*r)[0] == 20}
    ensures {(*r)[0] == old(*r)[0]}
{
    (*r)[0] = 7;
    return;
}

#[verified]
fn main()->i64 {
    let mut data:[i64;2] = [10,20];
    bad(&mut data[1..2]);
    return data[1];
}
