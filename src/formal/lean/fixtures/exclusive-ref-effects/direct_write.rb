#[verified] #[total]
fn write(r:&mut [i64;4],i:u64,v:i64)
    requires {i < 4}
    ensures {(*r)[i] == v}
    ensures {forall j:u64 in 0..4 {j == i || (*r)[j] == old(*r)[j]}}
{
    (*r)[i] = v;
    return;
}

#[verified]
fn main()->i64 ensures {result == 16} {
    let mut data:[i64;4] = [1,2,3,4];
    write(&mut data,2,9);
    return data[0] + data[1] + data[2] + data[3];
}
