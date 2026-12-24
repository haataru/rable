#[verified]
#[total]
fn keep(a: &[i64], b: &mut [i64]) {
    return;
}

#[verified]
fn main() -> i64 {
    let mut data: [i64; 4] = [1, 2, 3, 4];
    keep(&data[0..2], &mut data[2..4]);
    return 0;
}
