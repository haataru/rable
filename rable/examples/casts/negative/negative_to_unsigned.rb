#[verified]
fn cast_negative(x: i64) -> u8
    requires { x == -1 }
{
    return cast::<u8>(x);
}
