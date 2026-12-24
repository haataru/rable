struct Box<T> { value: T }
fn main() -> i64 {
    let mut x: Box<i8> = new Box<i8> { value: 1 };
    let other: Box<u8> = new Box<u8> { value: 1 };
    x = other;
    return 0;
}
