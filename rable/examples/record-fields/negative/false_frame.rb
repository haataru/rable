struct Inner { value: i64, valid: bool }
struct Outer { inner: Inner, stable: i64 }
#[verified]
#[total]
fn bad(input: Outer) -> Outer
    requires { input.stable == 9 }
    ensures { result.stable == old(input).stable }
{
    let mut r: Outer = input;
    r.stable = 10;
    return r;
}
