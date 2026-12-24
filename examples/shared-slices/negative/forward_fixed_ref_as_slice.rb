#[total]
fn length(r: &[i64])->u64 { return (*r).len(); }
#[total]
fn invalid(r: &[i64;2])->u64 { return length(r); }
fn main()->u64 { return 0; }
