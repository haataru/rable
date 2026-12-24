#[verified]
#[total]
fn invalid(r: &[i64], i:u64) -> i64
    requires { (*r).len() == 2 }
    requires { i == 2 }
    requires { (*r)[0] == 7 }
{
    return (*r)[i];
}
fn main()->i64 { return 0; }
