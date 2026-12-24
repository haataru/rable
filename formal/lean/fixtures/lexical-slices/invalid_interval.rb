#[verified] #[total]
fn bad(lo:u64,hi:u64)->i64 requires {lo == 3} requires {hi == 2} {
    let data:[i64;4] = [10,20,30,40];
    let s:&[i64] = &data[lo..hi];
    return cast::<i64>(s.len());
}

#[verified]
fn main()->i64 { return bad(3,2); }
