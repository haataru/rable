#[verified] #[total]
fn bad(x: u8) -> u8
    ensures { (x >> 8) == 0 }
{
    return 0;
}
