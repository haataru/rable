enum Maybe { None, Some(i64) }
fn main() -> i64 {
    return payload(Maybe::None, Maybe::Some, 0);
}
