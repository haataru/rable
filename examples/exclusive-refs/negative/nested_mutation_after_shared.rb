#[total]
fn mutate(r: &mut [i64; 1]) -> i64 { (*r)[0] = 2; return 0; }
#[total]
fn consume(r: &[i64; 1], x: i64) -> i64 { return x; }
fn main() -> i64 {
    let mut data: [i64; 1] = [1];
    return consume(&data, mutate(&mut data));
}
