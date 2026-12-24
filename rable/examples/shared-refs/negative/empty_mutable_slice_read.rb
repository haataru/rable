// Dynamic exclusive views support indexing, but a zero-length view has no first cell.
#[total]
fn first(r: &mut [i64]) -> i64 { return (*r)[0]; }
fn main() -> i64 { return 0; }
