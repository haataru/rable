#[total]
fn identity<T>(x:T)->T { return identity::<T>(x); }
fn main()->i64 { return identity::<i64>(1); }
