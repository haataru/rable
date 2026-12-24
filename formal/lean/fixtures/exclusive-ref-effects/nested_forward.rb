#[verified] #[total]
fn set(r:&mut [i64;1],v:i64) ensures {(*r)[0] == v} {
    (*r)[0] = v;
    return;
}

#[verified] #[total]
fn forward(r:&mut [i64;1],v:i64) ensures {(*r)[0] == v} {
    set(r,v);
    return;
}

#[verified]
fn main()->i64 ensures {result == 8} {
    let mut data:[i64;1] = [1];
    if true {
        let r = &mut data;
        forward(r,8);
    }
    return data[0];
}
