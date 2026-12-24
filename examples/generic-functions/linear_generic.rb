// Each concrete specialization proves its own bounds and postcondition.
#[verified]
#[total]
fn bump<T>(x: T) -> T
    requires { 0 <= x && x < 100 }
    ensures { result == x + 1 }
{
    return x + 1;
}

#[verified]
fn main() -> i64
    ensures { result == 42 }
{
    let a: i64 = bump::<i64>(9);
    let b: u16 = bump::<u16>(31);
    return a + cast::<i64>(b);
}
