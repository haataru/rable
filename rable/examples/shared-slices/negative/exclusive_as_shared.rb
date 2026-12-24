#[total]
fn length(r: &[i64])->u64 { return (*r).len(); }
fn main()->u64 {
    let mut data:[i64;2] = [1,2];
    let s = &mut data[0..1];
    return length(s);
}
