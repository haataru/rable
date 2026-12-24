#[verified] #[total]
fn main() -> i64 ensures { result == -9223372036854775808 } {
    let one: i64 = 1;
    let maximum: i64 = 9223372036854775807;
    let minimum: i64 = one << 63;
    assert((minimum >> 63) == -1);
    assert((minimum >> 0) == minimum);
    assert((maximum << 1) == -2);
    assert((~maximum) == minimum);
    return minimum;
}
