#[verified] #[total]
fn recurse<T>(x:T)->T ensures {result == x} {
    return recurse::<T>(x);
}

#[verified]
fn main()->i64 { return recurse::<i64>(0); }
