#[verified] #[total]
fn update(a:&mut [i64;1],b:&mut [i64;1]) {
    (*a)[0] = 2;
    (*b)[0] = 3;
    return;
}

#[verified]
fn main()->i64 {
    let mut data:[i64;1] = [1];
    update(&mut data,&mut data);
    return data[0];
}
