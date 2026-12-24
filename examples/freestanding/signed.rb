#[verified]
#[total]
fn signed_value() -> i8
    ensures { result == -7 }
{
    return -7;
}
