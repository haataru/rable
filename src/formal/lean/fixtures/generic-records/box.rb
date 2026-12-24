struct Box<T> { value: T }
#[verified]
#[total]
fn make(x: i16) -> Box<i16>
    ensures { result.value == old(x) }
{
    return new Box<i16> { value: x };
}
#[verified]
#[total]
fn main() -> i16 ensures { result == 127 } {
    let b: Box<i16> = make(127);
    let c: Box<bool> = new Box<bool> { value: true };
    if c.value { return b.value; } else { return 0; }
}
