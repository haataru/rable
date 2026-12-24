#[verified]
#[total]
fn inc(x: i8) -> i8
    requires { x <= 126 }
    ensures { result == old(x) + 1 }
{
    return x + 1;
}
#[verified]
#[total]
fn main() -> i8 ensures { result == 127 } {
    return inc(126);
}
