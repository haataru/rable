// Both branches are verified under their guards. The result is a clamped value.
#[verified]
#[total]
fn clamp_zero(x: i64) -> i64
    ensures { result >= 0 }
    ensures { x < 0 || result == x }
    ensures { x >= 0 || result == 0 }
{
    if x < 0 {
        return 0;
    } else {
        return x;
    }
}

#[verified]
fn main() -> i64
    ensures { result == 6 }
{
    let a: i64 = clamp_zero(-10);
    let b: i64 = clamp_zero(6);
    return a + b;
}
