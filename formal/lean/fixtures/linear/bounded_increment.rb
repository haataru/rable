#[total]
fn increment(x: i64) -> i64
  requires { 0 <= x && x < 100 }
  ensures { 0 <= result && result <= 100 }
{
  return x + 1;
}
