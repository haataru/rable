#[total]
fn write(r: &[i64; 4]) -> i64 {
    (*r)[0] = 9;
    return (*r)[0];
}
fn main() -> i64 { return 0; }
