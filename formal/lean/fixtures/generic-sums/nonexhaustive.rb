enum Option<T> { None, Some(T) }
fn main()->i64 {
    match Option::<i64>::Some(1) {
        Option::<i64>::Some(v) => { return v; },
    }
}
