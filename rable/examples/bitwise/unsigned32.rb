#[verified] #[total]
fn main() -> u32 ensures { result == 2147483648 } {
    let one: u32 = 1;
    let maximum: u32 = 4294967295;
    let high: u32 = one << 31;
    assert((high >> 31) == 1);
    assert((maximum << 1) == 4294967294);
    assert((maximum & high) == high);
    assert((high ^ high) == 0);
    return high;
}
