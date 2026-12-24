#[verified] #[total]
fn write_after(snapshot:i64,r:&mut [i64;1])->i64
    ensures {result == snapshot}
    ensures {(*r)[0] == 9}
{
    (*r)[0] = 9;
    return snapshot;
}

#[verified]
fn main()->i64 ensures {result == 29} {
    let mut data:[i64;1] = [2];
    let observed = write_after(data[0],&mut data);
    return observed*10 + data[0];
}
