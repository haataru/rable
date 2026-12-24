#[total]
fn first(r: &[i64; 4]) -> i64 { return (*r)[0]; }
#[total]
fn broken(r: &[i64; 4]) -> i64 {
    return first(&*r);
}
fn main() -> i64 { return 0; }
