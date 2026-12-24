#[total] fn consume(s: &[i64]) -> u64 { return s.len(); }
fn main() -> u64 {
    let data: [i64; 4] = [1, 2, 3, 4];
    let s = &data[1..3];
    return consume(s);
}
