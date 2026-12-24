#[verified] #[total]
fn arithmetic_shift(x: i32, count: u64) -> i32
    requires { count < 32 }
    ensures { result == (old(x) >> count) }
{
    return x >> count;
}
#[verified] #[total]
fn main() -> i32 ensures { result == -2 } {
    let one: i32 = 1;
    let minimum: i32 = one << 31;
    let maximum: i32 = 2147483647;
    assert(arithmetic_shift(minimum, 31) == -1);
    assert(arithmetic_shift(minimum, 0) == minimum);
    assert((minimum & maximum) == 0);
    return maximum << 1;
}
