#[verified]
#[total]
fn multiply(x: u8, y: u8) -> u8
    requires { x * y <= 255 }
    ensures { result == x * y }
{
    return x * y;
}

#[verified]
fn main() -> u8
    ensures { result == 252 }
{
    return multiply(21, 12);
}
