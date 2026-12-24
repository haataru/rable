#[verified]
#[total]
fn inc(x: i8) -> i64
    ensures { result == cast::<i64>(old(x) + 1) }
{
    return cast::<i64>(x) + 1;
}
#[verified]
#[total]
fn main() -> i64 ensures { result == 128 } {
    return inc(127);
}
