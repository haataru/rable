enum Option<T> { None, Some(T) }
fn wrong(x:Option<&[u16;2]>) {}
