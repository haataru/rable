#[verified] #[total]
fn length(r:&[i64])->u64 { return (*r).len(); }

#[verified]
fn main()->i64 {
    let mut data:[i64;4] = [10,20,30,40];
    let s = &mut data[1..3];
    return cast::<i64>(length(s));
}
