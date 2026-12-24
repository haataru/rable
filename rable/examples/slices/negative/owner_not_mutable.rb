fn main() -> i64 {
    let data: [i64; 4] = [1, 2, 3, 4];
    let s: &mut [i64] = &mut data[1..2];
    return s[0];
}
