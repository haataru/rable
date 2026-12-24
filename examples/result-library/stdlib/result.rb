// Distinct type arguments select a distinct nominal specialization.
pub enum Result<T, E> { Ok(T), Err(E) }

#[verified]
#[total]
pub fn is_ok<T, E>(value: Result<T, E>) -> bool
    ensures { result == is_variant(value, Result::<T, E>::Ok) }
{
    match value {
        Result::<T, E>::Ok(v) => { return true; },
        Result::<T, E>::Err(e) => { return false; },
    }
}
