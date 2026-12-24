#[total]
fn both(a: &mut [i64; 1], b: &mut [i64; 1]) -> i64 { return 0; }
fn main() -> i64 {
    let mut data: [i64; 1] = [1];
    return both(&mut data, &mut data);
}
