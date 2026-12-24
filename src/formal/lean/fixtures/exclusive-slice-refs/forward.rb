#[verified] #[total]
fn write_first(r:&mut [i64])
    requires {(*r).len() == 2}
    ensures {(*r)[0] == 7}
    ensures {(*r)[1] == old(*r)[1]}
{
    (*r)[0] = 7;
    return;
}

#[verified] #[total]
fn forward(r:&mut [i64])
    requires {(*r).len() == 2}
    ensures {(*r)[0] == 7}
    ensures {(*r)[1] == old(*r)[1]}
{
    write_first(r);
    return;
}

#[verified]
fn main()->i64 ensures {result == 87} {
    let mut data:[i64;4] = [10,20,30,40];
    forward(&mut data[1..3]);
    assert(data[0] == 10 && data[3] == 40);
    return data[0] + data[1] + data[2] + data[3];
}
