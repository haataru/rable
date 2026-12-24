#[verified]
fn invalid(data: [i64; 4], end: u64) -> u64
    requires { end == 5 }
{
    let s = &data[0..end];
    return s.len();
}
fn main() -> i64 { return 0; }
