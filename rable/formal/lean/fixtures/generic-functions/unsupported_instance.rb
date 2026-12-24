#[total] fn marker<T>() -> i64 { return 1; }
fn main() -> i64 { return marker::<&i64>(); }
