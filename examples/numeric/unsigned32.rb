#[verified]
#[total]
fn bump(x: u32) -> u32
    requires { x < 4294967295 }
    ensures { result == x + 1 }
{
    return x + 1;
}

#[verified]
fn main() -> u32
    ensures { result == 4294967295 }
{
    return bump(4294967294);
}
