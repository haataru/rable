enum Option<T> { None, Some(T) }
fn main()->i64 {
    return cast::<i64>(payload(Option::<i8>::Some(1),Option::<u8>::Some,0));
}
