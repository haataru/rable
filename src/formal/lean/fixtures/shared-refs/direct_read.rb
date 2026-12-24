#[verified] #[total]
fn read(r:&[i64;4],i:u64)->i64
    requires {i < (*r).len()}
    ensures {result == old(*r)[i]}
{
    return (*r)[i];
}

#[verified]
fn main()->i64 ensures {result == 3} {
    let data:[i64;4] = [1,2,3,4];
    return read(&data,2);
}
