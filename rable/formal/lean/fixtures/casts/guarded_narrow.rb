#[verified]
#[total]
fn narrow(x: i64) -> u8
    requires { x >= 0 }
    requires { x <= 255 }
    ensures { result == cast::<u8>(old(x)) }
{
    return cast::<u8>(x);
}
#[verified]
#[total]
fn main() -> u8 ensures { result == 255 } {
    return narrow(255);
}
