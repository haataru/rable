enum Result<T, E> { Ok(T), Err(E) }
#[verified]
fn main() -> i64 {
    let r: Result<i64> = Result::<i64>::Ok(42);
    return 0;
}
