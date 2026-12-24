struct Box<T> { value: T }
fn main() -> i64 {
    let v: Box<Box<i64>> = new Box<Box<u64>> { value: new Box<u64> { value: 42 } };
    return 0;
}
