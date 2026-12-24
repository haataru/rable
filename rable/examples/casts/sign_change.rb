#[verified]
#[total]
fn to_signed(x: u64) -> i64
    requires { x <= 9223372036854775807 }
    ensures { result == cast::<i64>(x) }
{
    return cast::<i64>(x);
}

#[verified]
fn main() -> i64
    ensures { result == 9223372036854775807 }
{
    let upper: u64 = 9223372036854775807;
    return to_signed(upper);
}
