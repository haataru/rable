enum Maybe { None, Some(i64) }
fn main() -> i64 {
    match Maybe::Some(1) {
        Maybe::Some(x) => { return x; },
    }
}
