#[verified] #[total]
fn change(r:&mut [i64;2])->i64 {
    (*r)[0] = 9;
    return 0;
}

#[verified] #[total]
fn consume(r:&mut [i64],v:i64)->i64 { return v; }

#[verified]
fn main()->i64 {
    let mut data:[i64;2] = [10,20];
    return consume(&mut data[0..1],change(&mut data));
}
