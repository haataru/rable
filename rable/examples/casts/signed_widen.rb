#[verified]
#[total]
fn widen(x: i8) -> i64
    ensures { result == cast::<i64>(x) }
{
    return cast::<i64>(x);
}

#[verified]
fn main() -> i64
    ensures { result == -128 }
{
    let low: i8 = -128;
    return widen(low);
}
