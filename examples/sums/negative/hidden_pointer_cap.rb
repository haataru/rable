enum Big { Packed(i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64) }
#[total]
fn unsupported(b: Big, a: [u8;16]) -> Big { return b; }
fn main() -> i64 { return 0; }
