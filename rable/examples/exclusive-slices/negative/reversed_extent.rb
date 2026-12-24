#[verified]
#[total]
fn keep(r: &mut [i64]) {
    return;
}

#[verified]
fn main() -> i64 {
    let mut data: [i64; 4] = [1, 2, 3, 4];
    keep(&mut data[3..2]);
    return 0;
}
