struct Inner { value: i64 }
struct Outer { inner: Inner }
#[verified]
#[total]
fn main() -> i64 {
    let saved: Outer = new Outer { inner: new Inner { value: 42 } };
    return saved.inner.missing;
}
