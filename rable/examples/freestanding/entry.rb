// Closed computation, not a Linux process or boot entry.
#[verified]
#[total]
fn advance(x: i64) -> i64
    requires { 0 <= x && x < 100 }
    ensures { result == old(x) + 1 }
{
    return x + 1;
}

// This function is not reachable from the selected entry and must not be
// exported as an additional C/System V symbol by the freestanding object.
#[verified]
#[total]
fn unused() -> i64
    ensures { result == 99 }
{
    return 99;
}

#[verified]
#[total]
fn boot_value() -> i64
    ensures { result == 42 }
{
    return advance(41);
}
