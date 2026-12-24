struct Box<T> { value: T }
fn main() -> i64 {
    let v: Box<i64,u64> = new Box<i64,u64> { value: 42 };
    return 0;
}
