// An ordinary generic nominal sum, not a compiler-recognized option type.
pub enum Option<T> { None, Some(T) }

#[verified]
#[total]
pub fn some<T>(value: T) -> Option<T>
    ensures { is_variant(result, Option::<T>::Some) }
    ensures { payload(result, Option::<T>::Some, 0) == value }
{
    return Option::<T>::Some(value);
}

#[verified]
#[total]
pub fn none<T>() -> Option<T>
    ensures { is_variant(result, Option::<T>::None) }
{
    return Option::<T>::None;
}

#[verified]
#[total]
pub fn unwrap_or<T>(value: Option<T>, fallback: T) -> T
    ensures { !is_variant(value, Option::<T>::Some) || result == payload(value, Option::<T>::Some, 0) }
    ensures { !is_variant(value, Option::<T>::None) || result == fallback }
{
    match value {
        Option::<T>::Some(v) => { return v; },
        Option::<T>::None => { return fallback; },
    }
}
