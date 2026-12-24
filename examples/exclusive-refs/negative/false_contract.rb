#[verified]
#[total]
fn invalid(r: &mut [i64; 1]) -> i64
    requires { (*r)[0] == 7 }
    ensures { (*r)[0] == old(*r)[0] + 1 }
{
    (*r)[0] = 9;
    return 0;
}
fn main() -> i64 { return 0; }
