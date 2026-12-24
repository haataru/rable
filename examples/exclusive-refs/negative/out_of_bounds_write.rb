#[total]
fn invalid(r: &mut [i64; 2], i: u64) -> i64
    requires { i == 2 }
    requires { (*r)[0] == 7 }
{
    (*r)[i] = 9;
    return 0;
}
fn main() -> i64 { return 0; }
