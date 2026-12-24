#[verified] #[total]
fn bad(x: u8) -> u8
    requires { x == 0 }
    ensures { result == x }
{
    return ~x;
}
