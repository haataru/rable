fn main() -> i64 {
    let data: [i64; 4] = [1, 2, 3, 4];
    let s = &data[1..3];
    let i: i64 = 0;
    return s[i];
}
