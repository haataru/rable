// Either a successful value or a recoverable error. Both payloads are owned.
pub enum Result<T, E> { Ok(T), Err(E) }

// An optional ordinary value, with no sentinel payload.
pub enum Option<T> { None, Some(T) }
