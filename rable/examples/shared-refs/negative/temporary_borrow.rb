#[total]
fn first(r: &[i64; 4]) -> i64 { return (*r)[0]; }
fn main() -> i64 {
    return first(&[1,2,3,4]);
}
