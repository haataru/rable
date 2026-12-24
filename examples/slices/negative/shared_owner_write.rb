fn main() -> i64 {
    let mut data: [i64; 4] = [1, 2, 3, 4];
    let s: &[i64] = &data[1..3];
    data[0] = 9;
    return s[0];
}
