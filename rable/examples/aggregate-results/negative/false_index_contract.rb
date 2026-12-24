#[verified]
#[total]
fn wrong(a: [u8; 2]) -> [u8; 2]
    requires { a[0] == 2 && a[1] == 3 }
    ensures { result[0] == old(a)[0] }
{
    return [a[1], a[0]];
}
fn main() -> i64 { return 0; }
