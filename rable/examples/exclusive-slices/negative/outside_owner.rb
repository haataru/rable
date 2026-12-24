#[verified]
#[total]
fn keep(r: &mut [i64]) {
    return;
}

#[verified]
fn main() -> i64 {
    let mut data: [i64; 2] = [1, 2];
    keep(&mut data[1..3]);
    return 0;
}
