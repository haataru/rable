#[verified] #[total]
fn bad(i:u64)->i64 requires {i == 2} {
    let data:[i64;4] = [10,20,30,40];
    let s:&[i64] = &data[1..3];
    return s[i];
}

#[verified]
fn main()->i64 { return bad(2); }
