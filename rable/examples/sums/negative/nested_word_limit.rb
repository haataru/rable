// Both variants contribute to the layout: 1 + (1 + 16) + 15 = 33 words.
enum Wide { Wrapped(Inner), Other([u8;15]) }
enum Inner { Empty, Bytes([u8;16]) }
fn main() -> i64 { return 0; }
