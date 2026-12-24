struct Inner { value: i64 }
struct Outer { inner: Inner }
#[verified]
#[total]
fn wrong(r: Outer) -> Outer
    requires { r.inner.value == 7 }
    ensures { result.inner.value == old(r).inner.value + 1 }
{
    return r;
}
