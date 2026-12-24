struct Box<T> { value:T }
fn main() -> i64 {
    if false {
        let v: Box<i64,u64> = new Box<i64,u64> { value: 1 };
        return 1;
    } else {
        return 0;
    }
}
