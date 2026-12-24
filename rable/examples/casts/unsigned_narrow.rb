#[verified]
#[total]
fn narrow(x: u32) -> u8
    requires { x <= 255 }
    ensures { result == cast::<u8>(x) }
{
    return cast::<u8>(x);
}

#[verified]
fn main() -> u8
    ensures { result == 255 }
{
    let x: u32 = 255;
    return narrow(x);
}
