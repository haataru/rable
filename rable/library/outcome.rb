// Either a successful value or a recoverable error. Both payloads are owned.
pub enum Result<T, E> { Ok(T), Err(E) }

// An optional ordinary value, with no sentinel payload.
pub enum Option<T> { None, Some(T) }

impl<T> Option<T> {
    #[total]
    pub fn is_some(self: Option<T>) -> bool
        ensures { result == is_variant(old(self), Option::<T>::Some) }
    {
        return is_variant(self, Option::<T>::Some);
    }

    #[total]
    pub fn ok_or<E>(self: Option<T>, error: E) -> Result<T, E>
        ensures { is_variant(result, Result::<T, E>::Ok) ==
                  is_variant(old(self), Option::<T>::Some) }
        ensures { !is_variant(old(self), Option::<T>::Some) ||
                  payload(result, Result::<T, E>::Ok, 0) ==
                  payload(old(self), Option::<T>::Some, 0) }
        ensures { !is_variant(old(self), Option::<T>::None) ||
                  payload(result, Result::<T, E>::Err, 0) == old(error) }
    {
        match self {
            Option::<T>::Some(value) => { return Result::<T, E>::Ok(value); },
            Option::<T>::None => { return Result::<T, E>::Err(error); },
        }
    }

    #[total]
    pub fn value_or(self: Option<T>, fallback: T) -> T
        ensures { !is_variant(old(self), Option::<T>::Some) ||
                  result == payload(old(self), Option::<T>::Some, 0) }
        ensures { !is_variant(old(self), Option::<T>::None) || result == old(fallback) }
    {
        match self {
            Option::<T>::Some(value) => { return value; },
            Option::<T>::None => { return fallback; },
        }
    }
}

impl<T, E> Result<T, E> {
    #[total]
    pub fn is_ok(self: Result<T, E>) -> bool
        ensures { result == is_variant(old(self), Result::<T, E>::Ok) }
    {
        return is_variant(self, Result::<T, E>::Ok);
    }

    #[total]
    pub fn value_or(self: Result<T, E>, fallback: T) -> T
        ensures { !is_variant(old(self), Result::<T, E>::Ok) ||
                  result == payload(old(self), Result::<T, E>::Ok, 0) }
        ensures { !is_variant(old(self), Result::<T, E>::Err) || result == old(fallback) }
    {
        match self {
            Result::<T, E>::Ok(value) => { return value; },
            Result::<T, E>::Err(error) => { return fallback; },
        }
    }
}
