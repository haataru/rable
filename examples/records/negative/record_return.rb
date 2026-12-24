// Aggregate helper returns are supported; aggregate process entry results are not.
struct Point { x: i16 }
fn main() -> Point { return new Point { x: 1 }; }
