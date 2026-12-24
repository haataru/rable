#[verified]
#[total]
fn decrement(x: i8) -> i8
    requires { x > -128 }
    ensures { result == x - 1 }
{
    return x - 1;
}

// Canonical native return carries sign extension, not just 0x80.
#[verified]
fn main() -> i8
    ensures { result == -128 }
{
    return decrement(-127);
}
