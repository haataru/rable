#[verified]
#[total]
fn read_interior(data: [i64; 4], start: u64, end: u64, i: u64) -> i64
    requires { start <= end && end <= 4 }
    requires { i < end - start }
    ensures { result == data[start + i] }
{
    let s: &[i64] = &data[start..end];
    return s[i];
}

#[verified]
fn main() -> i64
    ensures { result == 60 }
{
    let data: [i64; 4] = [10, 20, 30, 40];
    let left: &[i64] = &data[1..3];
    let right: &[i64] = &data[2..4];
    // Multiple shared views and direct owner reads are compatible.
    let x: i64 = left[0];
    let y: i64 = right[0];
    return x + y + data[0];
}
