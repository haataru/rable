#[verified]
#[total]
fn narrow(x: i32) -> i8
    requires { -128 <= x && x <= 127 }
    ensures { result == cast::<i8>(x) }
{
    return cast::<i8>(x);
}

#[verified]
fn main() -> i8
    ensures { result == -7 }
{
    return narrow(-7);
}
