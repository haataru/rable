struct Box<T> { value: T }
#[verified]
#[total]
fn bad(b: Box<i16>) -> i16
    requires { b.value == 7 }
    ensures { result == 0 }
{
    return b.value;
}
