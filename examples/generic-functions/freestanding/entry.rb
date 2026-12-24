#[verified]
#[total]
fn identity<T>(x: T) -> T
    ensures { result == old(x) }
{
    return x;
}

#[verified]
#[total]
fn boot_value() -> i64
    ensures { result == 42 }
{
    return identity::<i64>(42);
}
