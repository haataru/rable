// Exclusive fixed-array refs are supported now; unsized slices are not.
#[total]
fn first(r: &mut [i64]) -> i64 { return (*r)[0]; }
fn main() -> i64 { return 0; }
