#[verified]
#[total]
pub fn identity<T>(x: T) -> T
    ensures { result == old(x) }
{
    return x;
}
