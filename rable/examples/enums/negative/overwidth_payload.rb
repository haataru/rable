// A 32-word array payload would exceed the 32-word sum ABI including its tag.
enum State { Idle, Ready([i64; 32]) }
fn main() -> i64 { return 0; }
