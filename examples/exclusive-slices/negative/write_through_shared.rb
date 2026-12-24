#[verified]
#[total]
fn invalid(r: &[i64])
    requires { (*r).len() > 0 }
{
    (*r)[0] = 42;
}
