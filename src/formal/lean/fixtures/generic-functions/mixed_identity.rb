#[verified] #[total]
fn identity<T>(x:T)->T ensures {result == old(x)} {
    return x;
}

#[verified]
fn main()->i64 ensures {result == 7} {
    let a:i16 = -3;
    let b:u8 = 10;
    return cast::<i64>(identity::<i16>(a)) + cast::<i64>(identity::<u8>(b));
}
