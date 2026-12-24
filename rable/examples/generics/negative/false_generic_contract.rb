struct Box<T> { value:T }
#[verified]
#[total]
fn wrong(b: Box<i8>) -> Box<i8>
    requires { b.value == 7 }
    ensures { result.value == old(b).value }
{
    return new Box<i8> { value: 8 };
}
fn main() -> i64 { return 0; }
