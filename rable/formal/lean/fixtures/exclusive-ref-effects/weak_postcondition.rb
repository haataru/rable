#[verified] #[total]
fn update(r:&mut [i64;1]) {
    (*r)[0] = 9;
    return;
}

#[verified]
fn main()->i64 ensures {result == 1} {
    let mut data:[i64;1] = [1];
    update(&mut data);
    return data[0];
}
