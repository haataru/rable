#[verified] #[total]
fn main() -> i8 ensures { result == -1 } {
    let minimum: i8 = -128;
    let maximum: i8 = 127;
    assert((minimum << 0) == minimum);
    assert((minimum << 1) == 0);
    assert((minimum >> 7) == -1);
    assert((~maximum) == minimum);
    assert((maximum | minimum) == -1);
    return minimum >> 7;
}
