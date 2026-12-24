#[verified] #[total]
fn identity<T>(x:T)->T ensures {result == x} {
    return x;
}

#[verified] #[total]
fn identity_twice<A>(x:A)->A ensures {result == x} {
    return identity::<A>(identity::<A>(x));
}

#[verified]
fn main()->i64 ensures {result == 9} {
    let flag = identity_twice::<bool>(true);
    assert(flag);
    return identity_twice::<i64>(9);
}
