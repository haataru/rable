// Invalid even when the generic nominal declaration is not instantiated.
enum Broken<T> { Value(Unknown) }
#[verified]
fn main() -> i64 { return 0; }
