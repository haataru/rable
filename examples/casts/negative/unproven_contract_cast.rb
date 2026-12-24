#[verified]
fn main_helper(x: i64) -> u8
    ensures { result == cast::<u8>(x) }
{
    return 0;
}
