enum Maybe<T> { None, Some(T) }
#[total]
fn invalid<T>(x:Maybe<T>)->i64 {
    match x {
        Maybe::<i64>::None => { return 0; },
        Maybe::<u64>::Some(v) => { return 1; },
    }
}
fn main()->i64 { return 0; }
