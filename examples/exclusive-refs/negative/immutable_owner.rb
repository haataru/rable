#[total]
fn mutate(r: &mut [i64; 1]) -> i64 { (*r)[0] = 2; return 0; }
fn main() -> i64 {
    let data: [i64; 1] = [1];
    return mutate(&mut data);
}
