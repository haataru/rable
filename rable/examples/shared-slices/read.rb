#[verified]
#[total]
fn read(r: &[i64], i: u64) -> i64
    requires { i < (*r).len() }
    ensures { result == old(*r)[i] }
{
    return (*r)[i];
}

#[verified]
fn main() -> i64
    ensures { result == 60 }
{
    let data: [i64; 4] = [10, 20, 30, 40];
    let mut start: u64 = 1;
    let mut end: u64 = 3;
    let s = &data[start..end];
    start = 0;
    end = 4;
    let a: i64 = read(s, 0);
    let b: i64 = read(&data[2..4], 1);
    return a + b;
}
