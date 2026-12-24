#[total]
fn length(r: &[i64]) -> u64 { return (*r).len(); }
#[total]
fn invalid(data: [i64;4], start:u64, end:u64) -> u64
    requires { start == 3 && end == 2 }
{
    return length(&data[start..end]);
}
fn main()->i64 { return 0; }
