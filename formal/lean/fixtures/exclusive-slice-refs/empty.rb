#[verified] #[total]
fn empty(r:&mut [i64])
    requires {(*r).len() == 0}
    ensures {(*r).len() == old(*r).len()}
{
    return;
}

#[verified]
fn main()->i64 ensures {result == 100} {
    let mut data:[i64;4] = [10,20,30,40];
    empty(&mut data[4..4]);
    return data[0] + data[1] + data[2] + data[3];
}
