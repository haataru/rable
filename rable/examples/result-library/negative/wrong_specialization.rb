enum Option<T> { None, Some(T) }

#[verified]
fn main() -> i64 {
    let a: Option<i64> = Option::<u64>::None;
    return 0;
}
