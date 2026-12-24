#[total] fn identity<T>(x:T)->T { return x; }
#[total] fn unused<T>(x:T)->T { return identity::<Unknown>(x); }
fn main()->i64 { return 0; }
