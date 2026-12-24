// Dependency cycles are rejected even when a short-circuited branch would
// not evaluate the referenced constant.
const FIRST: bool = false && SECOND;
const SECOND: bool = FIRST;
#[verified]
fn main() -> i64 { return 0; }
