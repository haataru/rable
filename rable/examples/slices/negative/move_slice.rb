fn main() -> i64 {
    let data: [i64; 4] = [1, 2, 3, 4];
    let s: &[i64] = &data[1..3];
    let t = s;
    return t[0];
}
