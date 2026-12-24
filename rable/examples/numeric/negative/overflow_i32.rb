#[verified]
fn overflow(x: i32) -> i32
    requires { x == 2147483647 }
{
    return x + 1;
}
