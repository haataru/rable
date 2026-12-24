#[verified]
#[total]
fn entry(x: i64) -> i64
    ensures { result == x }
{
    return x;
}
