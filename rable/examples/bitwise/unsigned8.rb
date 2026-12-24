#[verified] #[total]
fn main() -> u8 ensures { result == 255 } {
    let zero: u8 = 0;
    let one: u8 = 1;
    let maximum: u8 = ~zero;
    assert((maximum >> 7) == one);
    assert((maximum << 7) == 128);
    assert((maximum << 0) == maximum);
    assert((maximum ^ maximum) == zero);
    return maximum;
}
