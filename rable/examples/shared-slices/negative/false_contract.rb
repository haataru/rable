#[verified]
#[total]
fn invalid(r: &[i64])->i64
    requires { (*r).len() == 2 }
    requires { (*r)[0] == 7 && (*r)[1] == 8 }
    ensures { result == old(*r)[0] }
{
    return (*r)[1];
}
fn main()->i64 { return 0; }
