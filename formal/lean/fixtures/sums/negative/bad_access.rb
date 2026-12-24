enum Reply { None, Fail(i64), Ok(i64, bool) }
#[verified]
#[total]
fn main() -> i64 {
    return payload(Reply::Fail(7), Reply::Ok, 0);
}
