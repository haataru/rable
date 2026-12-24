#[verified]
#[total]
fn first(data: [i64; 4]) -> i64 {
    return data[0];
}
#[verified]
#[total]
fn main() -> i64 {
    let bad: [i64; 3] = [1, 2, 3];
    return first(bad);
}
