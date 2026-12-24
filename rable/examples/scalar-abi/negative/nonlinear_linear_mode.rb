// The selected entry is closed and scalar; the whole source is ordinarily
// verifiable. Independent linear admission must still reject the nonlinear
// obligation in the unused helper rather than silently fall back.
#[verified]
fn square(x: i64) -> i64
    requires { -10 <= x && x <= 10 }
    ensures { result >= 0 }
{
    return x * x;
}

#[verified] #[total]
fn entry(x: i64) -> i64 ensures { result == x } { return x; }
