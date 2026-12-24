fn main() -> i64 {
    let mut data: [i64; 4] = [1, 2, 3, 4];
    let s: &mut [i64] = &mut data[1..3];
    let s: i64 = 1;
    return data[0] + s;
}
