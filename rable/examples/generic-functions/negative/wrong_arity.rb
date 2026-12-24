#[total] fn identity<T>(x:T)->T { return x; }
fn main()->i64 { return identity::<i64,u64>(1); }
