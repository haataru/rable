enum Reply { None, Fail(i64), Ok(i64, bool) }
#[verified]
#[total]
fn make(n: i64) -> Reply ensures { result == Reply::Ok(old(n), true) } {
    return Reply::Ok(n, true);
}
#[verified]
#[total]
fn score(r: Reply) -> i64
    ensures { (is_variant(old(r), Reply::None) && result == 0) || (is_variant(old(r), Reply::Fail) && result == payload(old(r), Reply::Fail, 0)) || (is_variant(old(r), Reply::Ok) && ((payload(old(r), Reply::Ok, 1) && result == payload(old(r), Reply::Ok, 0)) || (!payload(old(r), Reply::Ok, 1) && result == 0))) }
{
    match r {
        Reply::None => { return 0; },
        Reply::Fail(code) => { return code; },
        Reply::Ok(count, valid) => { if valid { return count; } else { return 0; } },
    }
}
#[verified]
#[total]
fn main() -> i64 ensures { result == 49 } {
    let first: Reply = make(42);
    let mut second: Reply = first;
    second = Reply::Fail(7);
    return score(first) + score(second);
}
