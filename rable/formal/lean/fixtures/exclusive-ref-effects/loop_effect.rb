#[verified] #[total]
fn tick(r:&mut [i64;1])
    requires {0 <= (*r)[0] && (*r)[0] < 100}
    ensures {(*r)[0] == old(*r)[0]+1}
{
    (*r)[0] = (*r)[0]+1;
    return;
}

#[verified] #[total]
fn main()->i64 ensures {result == 3} {
    let mut data:[i64;1] = [0];
    let mut i:i64 = 0;
    while i<3
        invariant {0 <= i && i <= 3}
        invariant {data[0] == i}
        decreases {3-i}
    {
        tick(&mut data);
        i = i+1;
    }
    return data[0];
}
