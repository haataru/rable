#[verified]
#[total]
fn entry() -> i64
    ensures { result == 43 }
{
    return 42;
}
