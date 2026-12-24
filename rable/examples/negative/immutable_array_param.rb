#[verified]
#[total]
fn first(data: [i64; 4]) -> i64 {
    data[0] = 9;
    return data[0];
}
#[verified]
#[total]
fn main() -> i64 {
    return first([1, 2, 3, 4]);
}
