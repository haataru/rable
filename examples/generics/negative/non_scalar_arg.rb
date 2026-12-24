struct Box<T> { value: T }
fn main() -> i64 {
    let v: Box<[i64;2]> = new Box<[i64;2]> { value: [1,2] };
    return 0;
}
