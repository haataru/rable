#[verified]
#[total]
fn advance(i: i64) -> i64
    requires { 0 <= i && i < 10 }
    ensures { result == i + 1 }
{
    return i + 1;
}

// Each iteration uses the symbolic postcondition of the helper to establish
// the next invariant and the strictly decreasing measure.
#[verified]
#[total]
fn main() -> i64
    ensures { result == 10 }
{
    let mut i: i64 = 0;
    while i < 10
        invariant { 0 <= i && i <= 10 }
        decreases { 10 - i }
    {
        i = advance(i);
    }
    return i;
}
