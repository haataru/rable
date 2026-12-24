#[verified] #[total]
fn logical_shift(x: u64, count: u64) -> u64
    requires { count < 64 }
    ensures { result == (old(x) >> count) }
{
    return x >> count;
}
#[verified] #[total]
fn main() -> u64 ensures { result == 18446744073709551615 } {
    let maximum: u64 = 18446744073709551615;
    let one: u64 = 1;
    assert(logical_shift(maximum, 63) == 1);
    assert(logical_shift(maximum, 0) == maximum);
    assert((one << 63) == 9223372036854775808);
    assert((maximum << 1) == 18446744073709551614);
    assert((~maximum) == 0);
    return maximum;
}
