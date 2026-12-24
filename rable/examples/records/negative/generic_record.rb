// Flat scalar type parameters are supported; aggregate template fields are not.
struct Point<T> { values: [T; 2] }
fn main() -> i16 { return 1; }
