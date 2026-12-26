// A 32-word argument plus a hidden result pointer is still above the private ABI cap.
enum Wide { Wrapped(Inner), Other([u8;15]) }
enum Inner { Empty, Bytes([u8;15]) }
#[total]
fn too_wide(x:Wide) -> Wide { return x; }
fn main() -> i64 { return 0; }
