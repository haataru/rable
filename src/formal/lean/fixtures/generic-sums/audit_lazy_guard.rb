enum Choice<T,E> { Ok(T), Err(E) }
#[total]
fn safe<T,E>(x:Choice<T,E>, fallback:T)->T
    ensures { !is_variant(old(x),Choice::<T,E>::Ok) || result==payload(old(x),Choice::<T,E>::Ok,0) }
    ensures { is_variant(old(x),Choice::<T,E>::Ok) || result==old(fallback) }
{
    if is_variant(x,Choice::<T,E>::Ok) {
        return payload(x,Choice::<T,E>::Ok,0);
    } else { return fallback; }
}
fn main()->i64 ensures { result==42 } {
    let ok:Choice<i64,bool> = Choice::<i64,bool>::Ok(40);
    let err:Choice<i64,bool> = Choice::<i64,bool>::Err(false);
    return safe::<i64,bool>(ok,0)+safe::<i64,bool>(err,2);
}
