#[verified] #[total]
fn false_identity<T>(x:T,y:T)->T ensures {result == old(x)} {
    return y;
}

#[verified]
fn main()->i64 {
    return cast::<i64>(false_identity::<i16>(1,2));
}
