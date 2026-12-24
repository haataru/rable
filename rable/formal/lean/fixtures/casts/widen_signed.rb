#[verified]
#[total]
fn widen(x: i8) -> i64
    ensures { result == cast::<i64>(old(x)) }
{
    return cast::<i64>(x);
}
#[verified]
#[total]
fn main() -> i64 ensures { result == -128 } {
    return widen(-128);
}
