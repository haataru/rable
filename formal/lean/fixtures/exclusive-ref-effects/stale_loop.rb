#[verified] #[total]
fn update(r:&mut [i64;1]) ensures {(*r)[0] == 9} {
    (*r)[0] = 9;
    return;
}

#[verified] #[total]
fn main()->i64 {
    let mut data:[i64;1] = [0];
    let mut i:i64 = 0;
    while i<3
        invariant {0 <= i && i <= 3}
        invariant {data[0] == 0}
        decreases {3-i}
    {
        update(&mut data);
        i = i+1;
    }
    return data[0];
}
