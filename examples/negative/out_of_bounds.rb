#[verified]
fn main() -> i64
    ensures { true }
{
    let data: [i64; 2] = [5, 8];
    return data[2];
}
