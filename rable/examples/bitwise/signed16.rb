#[verified] #[total]
fn main() -> i16 ensures { result == -32768 } {
    let one: i16 = 1;
    let maximum: i16 = 32767;
    let minimum: i16 = one << 15;
    assert((minimum >> 15) == -1);
    assert((maximum << 1) == -2);
    assert((~maximum) == minimum);
    assert((minimum ^ maximum) == -1);
    return minimum;
}
