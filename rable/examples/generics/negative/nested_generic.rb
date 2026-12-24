struct Box<T> { value: T }
fn main() -> i64 {
    let v: Box<Box<i64>> = new Box<Box<i64>> { value: new Box<i64> { value: 42 } };
    return 0;
}
