#[verified] #[total]
fn bad(x: i64, count: u64) -> i64
    requires { count == 18446744073709551615 }
{
    return x >> count;
}
