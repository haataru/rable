#[verified] #[total]
fn mutate(r:&mut [i64;1])->i64 {
    (*r)[0] = 9;
    return 0;
}

#[verified] #[total]
fn use_ref(r:&mut [i64;1],v:i64)->i64 { return v; }

#[verified]
fn main()->i64 {
    let mut data:[i64;1] = [2];
    return use_ref(&mut data,mutate(&mut data));
}
