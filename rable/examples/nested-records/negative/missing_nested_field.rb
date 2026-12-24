struct Inner { value: i64, valid: bool }
struct Outer { inner: Inner }
#[verified]
fn main() -> i64 {
    let bad: Outer = new Outer { inner: new Inner { value: 42 } };
    return 0;
}
