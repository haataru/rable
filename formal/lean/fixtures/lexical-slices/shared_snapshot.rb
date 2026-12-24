#[verified]
fn main()->i64 ensures {result == 60} {
    let data:[i64;4] = [10,20,30,40];
    let mut lo:u64 = 1;
    let mut hi:u64 = 3;
    let s:&[i64] = &data[lo..hi];
    lo = 0;
    hi = 4;
    assert(s.len() == 2);
    return data[0] + s[0] + s[1];
}
