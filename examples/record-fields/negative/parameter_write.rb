struct Inner { value: i64 }
struct Outer { inner: Inner }
#[verified]
#[total]
fn bad(r: Outer) -> Outer {
    r.inner.value = 42;
    return r;
}
