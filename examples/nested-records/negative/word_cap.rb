struct Group { a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64, h: u64 }
struct Wide { first: Group, second: Group, third: Group, last: Group }
struct TooLarge { wide: Wide, extra: bool }
#[verified]
fn main() -> i64 { return 0; }
