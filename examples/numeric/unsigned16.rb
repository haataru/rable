#[verified]
#[total]
fn bounded_add(x: u16, y: u16) -> u16
    requires { x + y <= 65535 }
    ensures { result == x + y }
{
    return x + y;
}

#[verified]
fn main() -> u16
    ensures { result == 65535 }
{
    return bounded_add(65000, 535);
}
