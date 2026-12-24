#[verified] #[total]
fn size(r:&[i64])->u64 { return (*r).len(); }

#[verified]
fn main()->i64 {
    let mut data:[i64;2] = [10,20];
    let s = &mut data[0..1];
    return cast::<i64>(size(s));
}
