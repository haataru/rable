#[verified]
#[total]
fn remainder(x: i8) -> i8
    requires { x == -11 }
    ensures { result == -2 }
{
    return x % 3;
}

#[verified]
fn main() -> i8
    ensures { result == -2 }
{
    return remainder(-11);
}
