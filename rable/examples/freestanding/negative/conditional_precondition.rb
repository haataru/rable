#[verified]
#[total]
fn entry() -> i64
    requires { 1 == 1 }
    ensures { result == 42 }
{
    return 42;
}
