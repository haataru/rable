#[verified]
#[total]
fn multiply(x: u16) -> u16
    requires { x <= 255 }
    ensures { result == old(x) * 257 }
{
    return x * 257;
}
#[verified]
#[total]
fn main() -> u16 ensures { result == 65535 } {
    return multiply(255);
}
