struct Inner { value: i64 }
struct Outer { inner: Inner }
#[verified]
fn main() -> i64
    ensures { result == 42 }
{
    let mut r: Outer = new Outer { inner: new Inner { value: 1 } };
    let before: Outer = r;
    r.inner.value = 42;
    // The earlier owned snapshot is independent, not an alias.
    return before.inner.value;
}
