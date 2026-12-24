struct Box<T> { value: T }

#[verified]
#[total]
fn identity<T>(x: T) -> T
    ensures { result == old(x) }
{
    return x;
}

#[verified]
#[total]
fn pack<T>(x: T) -> Box<T>
    ensures { result.value == x }
{
    return new Box<T> { value: identity::<T>(x) };
}

#[verified]
#[total]
fn unpack<T>(x: Box<T>) -> T
    ensures { result == old(x).value }
{
    return identity::<T>(x.value);
}

#[verified]
#[total]
fn roundtrip<T>(x: T) -> T
    ensures { result == x }
{
    return unpack::<T>(pack::<T>(x));
}

#[verified]
fn main() -> u16
    ensures { result == 65535 }
{
    let wide: u16 = roundtrip::<u16>(65535);
    let okay: bool = roundtrip::<bool>(true);
    if okay {
        return wide;
    } else {
        return 0;
    }
}
