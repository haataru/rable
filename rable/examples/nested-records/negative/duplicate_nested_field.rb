struct Inner { value: i64 }
struct Outer { inner: Inner }
#[verified]
fn main() -> i64 {
    let bad: Outer = new Outer { inner: new Inner { value: 1, value: 2 } };
    return 0;
}
