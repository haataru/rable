#[total] fn identity<T>(x:T)->T { return x; }
fn main()->i64 ensures { result == identity::<i64>(1) } { return 1; }
