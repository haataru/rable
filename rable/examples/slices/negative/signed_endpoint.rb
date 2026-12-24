fn main() -> i64 {
    let data: [i64; 4] = [1, 2, 3, 4];
    let start: i64 = 0;
    let s = &data[start..3];
    return s[0];
}
