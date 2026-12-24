#[total]
fn both(a: &mut [i64; 1], b: &mut [i64; 1]) -> i64 { return 0; }
#[total]
fn forward(r: &mut [i64; 1]) -> i64 { return both(r, r); }
fn main() -> i64 { return 0; }
