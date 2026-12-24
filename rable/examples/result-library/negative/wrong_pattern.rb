enum Option<T> { None, Some(T) }

#[verified]
fn main() -> i64 {
    let value: Option<i64> = Option::<i64>::Some(42);
    match value {
        Option::<u64>::None => { return 0; },
        Option::<i64>::Some(v) => { return v; },
    }
}
