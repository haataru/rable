#[verified]
#[total]
fn keep(r: &mut [i64]) {
    return;
}

#[verified]
fn main() -> i64 {
    let data: [i64; 2] = [1, 2];
    keep(&mut data[0..2]);
    return 0;
}
