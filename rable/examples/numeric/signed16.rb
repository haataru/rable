#[verified]
#[total]
fn quotient(x: i16) -> i16
    requires { x <= 0 }
    ensures { result <= 0 }
    ensures { x <= result * 3 && result * 3 - 2 <= x }
{
    return x / 3;
}

#[verified]
fn main() -> i16
    ensures { result == -10922 }
{
    return quotient(-32766);
}
