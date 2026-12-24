#[total]
fn increment(x: i64) -> i64
  requires { 0 <= x && x < 100 }
  ensures { result < 100 }
{
  return x + 1;
}
