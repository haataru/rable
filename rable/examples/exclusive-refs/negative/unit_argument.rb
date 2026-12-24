// Unit results are supported, but not a unit-valued ABI argument.
#[total]
fn value() {}
#[total]
fn invalid(x: ()) -> i64 { return 1; }
fn main() -> i64 { return invalid(value()); }
