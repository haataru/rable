#[verified]
#[total]
fn invalid(r: &mut [i64])
    requires { (*r).len() == 2 && (*r)[1] == 7 }
    ensures { (*r)[1] == old(*r)[1] }
{
    (*r)[1] = 8;
}
