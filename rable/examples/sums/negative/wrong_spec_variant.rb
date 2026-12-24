enum Maybe { None, Some(i64) }
#[total]
fn missing() -> Maybe
    ensures { payload(result, Maybe::Some, 0) == 0 }
{
    return Maybe::None;
}
fn main() -> i64 { return 0; }
