#[verified]
#[total]
fn affine(x: i64) -> i64
    requires { 0 <= x && x < 100 }
    ensures { result == 2 * x + 1 }
{
    return x * 2 + 1;
}

#[verified]
fn main() -> i64
    ensures { result == 41 }
{
    return affine(20);
}
