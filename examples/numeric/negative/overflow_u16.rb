#[verified]
fn overflow(x: u16) -> u16
    requires { x == 65535 }
{
    return x + 1;
}
