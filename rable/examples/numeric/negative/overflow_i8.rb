#[verified]
fn overflow(x: i8) -> i8
    requires { x == 127 }
{
    return x + 1;
}
