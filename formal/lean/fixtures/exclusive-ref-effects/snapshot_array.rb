#[verified] #[total]
fn write_after(snapshot:[i64;1],r:&mut [i64;1])->i64
    ensures {result == snapshot[0]}
    ensures {(*r)[0] == 9}
{
    (*r)[0] = 9;
    return snapshot[0];
}

#[verified]
fn main()->i64 ensures {result == 29} {
    let mut data:[i64;1] = [2];
    let observed = write_after(data,&mut data);
    return observed*10 + data[0];
}
