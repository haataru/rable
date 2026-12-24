#[total]
fn mutate(r: &mut [i64; 1]) -> i64 { (*r)[0] = 2; return 0; }
#[total]
fn consume(r: &mut [i64; 1], x: i64) -> i64 { return x; }
#[total]
fn forward(r: &mut [i64; 1]) -> i64 {
    return consume(r, mutate(r));
}
fn main() -> i64 { return 0; }
