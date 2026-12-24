struct Box<T> {value:T}

#[verified] #[total]
fn make_box<T>(x:T)->Box<T> ensures {result.value == x} {
    return new Box<T> {value:x};
}

#[verified]
fn main()->i64 ensures {result == 42} {
    return cast::<i64>(make_box::<u8>(42).value);
}
