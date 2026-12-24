enum Pair { None, Some(i64, i64) }
fn main() -> i64 {
    match Pair::Some(1,2) {
        Pair::None => { return 0; },
        Pair::Some(x,x) => { return x; },
    }
}
