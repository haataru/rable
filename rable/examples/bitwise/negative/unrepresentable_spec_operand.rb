#[verified] #[total]
fn bad(x: u8) -> u8
    requires { x == 255 }
    ensures { ((x + 1) & 255) == 0 }
{
    return 0;
}
