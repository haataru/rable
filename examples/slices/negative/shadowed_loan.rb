fn main() -> i64 {
    let mut data: [i64; 4] = [1, 2, 3, 4];
    let s: &mut [i64] = &mut data[1..3];
    if true {
        // The inner binding shadows the view name, not the live loan.
        let s: i64 = 1;
        return data[0] + s;
    }
    return s[0];
}
