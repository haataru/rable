#[total]
fn pick(x: i64) -> i64
  requires { x == 0 || x == 1 }
  ensures { result <= 1 }
{
  return x;
}
