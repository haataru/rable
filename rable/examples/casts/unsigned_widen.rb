#[verified]
#[total]
fn widen(x: u8) -> i64
    ensures { result == cast::<i64>(x) }
{
    return cast::<i64>(x);
}
#[verified]
fn main() -> i64
    ensures { result == 255 }
{
    let octet: u8 = 255;
    return widen(octet);
}
