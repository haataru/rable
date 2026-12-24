#[verified]
fn overflow(x: i16) -> i16
    requires { x == 32767 }
{
    return x + 1;
}
