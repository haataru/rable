enum Maybe { None, Some(i64) }
fn main() -> i64 {
    match Maybe::Some(1) {
        Maybe::None => { return 0; },
        Maybe::Some(x) => { return x; },
        Maybe::Some(y) => { return y; },
    }
}
