#[verified]
#[total]
fn invalid(r: &[i64; 4], i: u64) -> i64
    requires { i == 4 }
    requires { (*r)[0] == 7 }
{
    return (*r)[i];
}
fn main() -> i64 { return 0; }
