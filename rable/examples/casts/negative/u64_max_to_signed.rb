#[verified]
fn to_signed(x: u64) -> i64
    requires { x == 18446744073709551615 }
{
    return cast::<i64>(x);
}
