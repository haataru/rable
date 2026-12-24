struct Box<T> { value: T }
struct Outer { inner: Box<i64> }
#[verified]
fn main() -> i64 {
    let bad: Outer = new Outer { inner: new Box<u64> { value: 42 } };
    return 0;
}
