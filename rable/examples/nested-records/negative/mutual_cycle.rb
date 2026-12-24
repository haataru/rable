struct First { other: Second }
struct Second { other: First }
#[verified]
fn main() -> i64 { return 0; }
