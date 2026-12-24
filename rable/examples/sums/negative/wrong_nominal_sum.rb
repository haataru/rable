enum Maybe { None, Some(i64) }
enum Other { None, Some(i64) }
fn main() -> bool {
    return Maybe::Some(1) == Other::Some(1);
}
