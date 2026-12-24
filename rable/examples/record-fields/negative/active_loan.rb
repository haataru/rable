struct Inner { value: i64 }
struct Outer { inner: Inner }
#[verified]
fn main() -> i64 {
    let mut r: Outer = new Outer { inner: new Inner { value: 1 } };
    let view = &r;
    r.inner.value = 42;
    return 0;
}
