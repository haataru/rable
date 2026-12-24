#[verified]
fn invalid(data: [i64; 4], start: u64, end: u64) -> u64
    requires { start == 3 && end == 2 }
{
    let s = &data[start..end];
    return s.len();
}
fn main() -> i64 { return 0; }
