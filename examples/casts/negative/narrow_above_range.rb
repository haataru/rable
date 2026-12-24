#[verified]
fn narrow(x: u32) -> u8
    requires { x == 256 }
{
    return cast::<u8>(x);
}
