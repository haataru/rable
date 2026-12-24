struct Inner { value: i64 }
struct Outer { inner: Inner, stable: bool }
#[verified]
#[total]
fn bad(input: Outer) -> Outer
    requires { input.inner.value == 7 }
    ensures { result.inner.value == old(input).inner.value }
{
    let mut r: Outer = input;
    r.inner.value = 8;
    return r;
}
