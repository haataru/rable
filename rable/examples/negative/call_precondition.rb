// The callee itself is correct. Its caller violates the input contract.
#[verified]
#[total]
fn bounded_increment(x: i64) -> i64
    requires { 0 <= x && x < 4 }
    ensures { result == x + 1 }
{
    return x + 1;
}

#[verified]
#[total]
fn main() -> i64 {
    return bounded_increment(4);
}
