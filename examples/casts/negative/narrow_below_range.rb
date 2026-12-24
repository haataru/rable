#[verified]
fn narrow(x: i32) -> i8
    requires { x == -129 }
{
    return cast::<i8>(x);
}
