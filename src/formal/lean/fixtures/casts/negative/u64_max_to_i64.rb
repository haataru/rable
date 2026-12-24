#[verified]
#[total]
fn main() -> i64 {
    let x: u64 = 18446744073709551615;
    return cast::<i64>(x);
}
