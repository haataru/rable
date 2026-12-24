#[total] fn identity<T>(x:T)->T { return x; }
fn __rable_mono_fn_8_identity_i64()->i64 { return 0; }
fn main()->i64 { return identity::<i64>(1); }
