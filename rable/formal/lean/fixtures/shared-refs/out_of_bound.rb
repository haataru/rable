#[verified] #[total]
fn bad(r:&[i64;4],i:u64)->i64
    requires {i == 4}
{
    return (*r)[i];
}

#[verified]
fn main()->i64 {
    let data:[i64;4] = [1,2,3,4];
    return bad(&data,4);
}
