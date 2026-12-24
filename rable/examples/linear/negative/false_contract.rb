#[verified]
fn successor(x: i64) -> i64
    requires { x == 0 }
    ensures { result == 0 }
{
    return x + 1;
}
#[verified]
fn main() -> i64 {
    return 0;
}
