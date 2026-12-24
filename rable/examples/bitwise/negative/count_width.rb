#[verified] #[total]
fn bad(x: u8, count: u64) -> u8
    requires { count == 8 }
{
    return x << count;
}
