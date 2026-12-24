enum Reply { None, Fail(i64), Ok(i64, bool) }
#[verified]
#[total]
fn bad(r: Reply) -> i64
    requires { is_variant(r, Reply::Ok) }
    requires { payload(r, Reply::Ok, 0) == 42 }
    ensures { result == 0 }
{
    return payload(r, Reply::Ok, 0);
}
