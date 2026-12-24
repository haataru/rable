#[verified]
#[total]
fn read(r: &[i64; 4], i: u64) -> i64
    requires { i < (*r).len() }
    ensures { result == old(*r)[i] }
{
    return (*r)[i];
}

#[verified]
fn main() -> i64
    ensures { result == 50 }
{
    let data: [i64; 4] = [10, 20, 30, 40];
    let r = &data;
    let a: i64 = read(r, 1);
    let b: i64 = read(&data, 2);
    return a + b;
}
