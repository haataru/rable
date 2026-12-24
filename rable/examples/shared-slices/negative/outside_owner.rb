#[total]
fn length(r: &[i64]) -> u64 { return (*r).len(); }
#[total]
fn invalid(data: [i64;4], end:u64) -> u64
    requires { end == 5 }
{
    return length(&data[1..end]);
}
fn main()->i64 { return 0; }
