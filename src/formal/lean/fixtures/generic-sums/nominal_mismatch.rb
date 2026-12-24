enum Option<T> { None, Some(T) }
fn main()->bool {
    return Option::<i8>::Some(1)==Option::<u8>::Some(1);
}
