#[total]
fn length(r: &[i64])->u64 { return (*r).len(); }
#[total]
fn invalid(r: &[i64])->u64 { return length(&(*r)[0..1]); }
fn main()->u64 { return 0; }
