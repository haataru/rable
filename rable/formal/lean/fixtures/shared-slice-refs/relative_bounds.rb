#[verified] #[total]
fn bad(r:&[i64],i:u64)->i64
    requires {(*r).len() == 2 && i == 2}
{
    return (*r)[i];
}

#[verified]
fn main()->i64 {
    let data:[i64;4] = [10,20,30,40];
    return bad(&data[1..3],2);
}
