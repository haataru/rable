#[total]
fn length(r: &[i64])->u64 { return (*r).len(); }
fn main()->u64 {
    let data:[u64;2] = [1,2];
    return length(&data[0..2]);
}
