#[verified]
fn overflow(x: u32) -> u32
    requires { x == 4294967295 }
{
    return x + 1;
}
