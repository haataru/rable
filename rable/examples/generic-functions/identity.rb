#[verified]
#[total]
fn identity<T>(x: T) -> T
    ensures { result == old(x) }
{
    return x;
}

#[verified]
fn main() -> i64
    ensures { result == -7 }
{
    let signed: i8 = identity::<i8>(-7);
    let unsigned: u32 = identity::<u32>(4294967295);
    let wide: i16 = identity::<i16>(123);
    let flag: bool = identity::<bool>(true);
    if flag && unsigned == 4294967295 && wide == 123 {
        return cast::<i64>(signed);
    } else {
        return 0;
    }
}
