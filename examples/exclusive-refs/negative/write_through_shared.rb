#[total]
fn invalid(r: &[i64; 1]) -> i64 {
    (*r)[0] = 2;
    return (*r)[0];
}
fn main() -> i64 { return 0; }
