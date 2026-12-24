struct Box<T> { value: T }

#[verified]
#[total]
fn signed_value(b: Box<i8>) -> i8
    ensures { result == old(b).value }
{
    return b.value;
}

#[verified]
#[total]
fn unsigned_value(b: Box<u8>) -> u8
    ensures { result == b.value }
{
    return b.value;
}

#[verified]
fn main() -> i64
    ensures { result == 127 }
{
    let low: Box<i8> = new Box<i8> { value: -128 };
    let high: Box<u8> = new Box<u8> { value: 255 };
    return cast::<i64>(signed_value(low)) + cast::<i64>(unsigned_value(high));
}
