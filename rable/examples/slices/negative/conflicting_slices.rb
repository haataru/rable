fn main() -> i64 {
    let mut data: [i64; 4] = [1, 2, 3, 4];
    let a: &[i64] = &data[0..1];
    let b: &mut [i64] = &mut data[3..4];
    return b[0];
}
