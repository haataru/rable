#[total]
fn halve(x: i64) -> i64
  requires { 0 <= x && x <= 10 }
  ensures { result <= 10 }
{
  return x / 2;
}
