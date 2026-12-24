// Either a successful value or a recoverable error. Both payloads are owned.
pub enum Result<T, E> { Ok(T), Err(E) }
