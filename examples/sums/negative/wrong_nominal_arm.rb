enum Maybe { None, Some(i64) }
enum Other { None, Some(i64) }
fn main() -> i64 {
    match Maybe::Some(1) {
        Maybe::None => { return 0; },
        Other::Some(x) => { return x; },
    }
}
