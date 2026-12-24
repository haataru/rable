// The backing index 1+2 = 3 is valid for data, but index 2 is outside s.
#[verified]
fn invalid(data: [i64; 4], i: u64) -> i64
    requires { i == 2 }
{
    let s: &[i64] = &data[1..3];
    return s[i];
}
fn main() -> i64 { return 0; }
