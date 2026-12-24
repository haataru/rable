#[verified]
#[total]
fn bump(x: i32) -> i32
    requires { x < 2147483647 }
    ensures { result == x + 1 }
{
    return x + 1;
}

#[verified]
fn main() -> i32
    ensures { result == 2147483647 }
{
    return bump(2147483646);
}
