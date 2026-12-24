#[verified]
fn overflow(x: u8) -> u8
    requires { x == 255 }
{
    return x + 1;
}
