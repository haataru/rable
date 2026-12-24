#[verified] #[total]
fn mutate(r:&mut [i64;4])->i64 {
    (*r)[0] = 9;
    return 0;
}

#[verified] #[total]
fn select(r:&[i64],v:i64)->i64 { return v; }

#[verified]
fn main()->i64 {
    let mut data:[i64;4] = [10,20,30,40];
    return select(&data[1..3],mutate(&mut data));
}
