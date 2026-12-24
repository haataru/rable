enum Maybe { None, Some(i64) }
enum Other { None, Some(i64) }
fn main() -> i64 {
    return payload(Maybe::Some(1), Other::Some, 0);
}
