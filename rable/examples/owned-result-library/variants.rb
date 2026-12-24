// Ordinary user-defined generic sums; no built-in semantics.
pub enum Option<T> { None, Some(T) }
pub enum Result<T, E> { Ok(T), Err(E) }
