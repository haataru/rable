#[verified]
fn main()->i64 ensures {result == 0} {
    let data:[i64;4] = [1,2,3,4];
    let s:&[i64] = &data[2..2];
    assert(s.len() == 0);
    return 0;
}
