#[verified]
fn widen_sum(x: u8) -> i64
    requires { x == 255 }
{
    return cast::<i64>(x + 1);
}
