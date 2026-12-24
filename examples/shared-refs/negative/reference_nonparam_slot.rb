#[total]
fn copy_ref(r: &[i64; 4]) -> i64 {
    let other: &[i64; 4] = r;
    return (*other)[0];
}
fn main() -> i64 { return 0; }
