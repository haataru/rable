#[total]
fn narrow(x: i64) -> u8
  requires { 0 <= x && x <= 255 }
  ensures { cast::<i64>(result) == x }
{
  return cast::<u8>(x);
}
