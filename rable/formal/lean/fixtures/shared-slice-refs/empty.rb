#[verified] #[total]
fn length(r:&[i64])->u64
    ensures {result == old(*r).len()}
{
    return (*r).len();
}

#[verified]
fn main()->i64 ensures {result == 0} {
    let data:[i64;4] = [10,20,30,40];
    let s = &data[4..4];
    return cast::<i64>(length(s));
}
