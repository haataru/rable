struct Inner { value: i64 }
struct Outer { inner: Inner }
#[verified]
fn main() -> i64 {
    // The nested path is valid, but the root local is immutable.
    let r: Outer = new Outer { inner: new Inner { value: 1 } };
    r.inner.value = 42;
    return r.inner.value;
}
