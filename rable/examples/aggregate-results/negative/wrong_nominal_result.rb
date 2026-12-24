struct Point { x: i16 }
struct Pixel { x: i16 }
#[verified]
#[total]
fn wrong() -> Point { return new Pixel { x: 1 }; }
fn main() -> i64 { return 0; }
