fn main() -> i64 {
    let data: [i64; 4] = [1, 2, 3, 4];
    let s: &[i64] = &data[1..3];
    let t: &[i64] = &s[0..1];
    return t[0];
}
