// Z3's ordinary verifier can admit this bounded nonlinear property.
// The linear certification mode must not pretend to certify it.
#[verified]
fn square(x: i64) -> i64
    requires { -10 <= x && x <= 10 }
    ensures { result >= 0 }
{
    return x * x;
}

#[verified]
fn main() -> i64
    ensures { result == 0 }
{
    return 0;
}
