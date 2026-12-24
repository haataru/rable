// The contract allows x = 1, but the result is 2. No native ELF may be built.
#[verified]
fn bounded_next(x: i64) -> i64
    requires { 0 <= x }
    requires { x <= 1 }
    ensures { result <= 1 }
{
    return x + 1;
}
