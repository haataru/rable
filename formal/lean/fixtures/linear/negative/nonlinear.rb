#[total]
fn square(x: i64) -> i64
  requires { 0 <= x && x <= 10 }
  ensures { result >= 0 }
{
  return x * x;
}
