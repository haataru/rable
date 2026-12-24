#[total]
fn first(r: &[i64; 4]) -> i64 { return (*r)[0]; }
fn main() -> i64 {
    let mut data: [i64; 4] = [1, 2, 3, 4];
    let loan = &mut data;
    return first(&data);
}
