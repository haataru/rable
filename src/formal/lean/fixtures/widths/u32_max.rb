#[verified]
#[total]
fn inc(x: u32) -> u32
    requires { x <= 4294967294 }
    ensures { result == old(x) + 1 }
{
    return x + 1;
}
#[verified]
#[total]
fn main() -> u32 ensures { result == 4294967295 } {
    return inc(4294967294);
}
