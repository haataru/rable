#[total]
fn consume(r: &mut [i64; 1], x: i64) -> i64 { return x; }
fn main() -> i64 {
    let mut data: [i64; 1] = [1];
    return consume(&mut data, data[0]);
}
