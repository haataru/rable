enum Maybe { None, Some(i64) }
#[total]
fn main() -> Maybe { return Maybe::Some(1); }
