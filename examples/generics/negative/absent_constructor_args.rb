struct Box<T> { value: T }
fn main() -> i64 {
    let v: Box<i64> = new Box { value: 42 };
    return 0;
}
