#[verified]
#[total]
fn invalid(r: &[i64; 4]) -> i64
    requires { (*r)[0] == 2 && (*r)[1] == 3 }
    ensures { result == old(*r)[0] }
{
    return (*r)[1];
}
fn main() -> i64 { return 0; }
