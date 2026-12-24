#[verified] #[total]
fn main() -> u16 ensures { result == 65535 } {
    let maximum: u16 = 65535;
    let low: u16 = maximum >> 15;
    assert(low == 1);
    assert((maximum << 15) == 32768);
    assert((maximum & 32768) == 32768);
    assert((~maximum) == 0);
    return maximum;
}
