// Even decreasing recursion is outside this MVP's acyclic call model.
#[verified]
#[total]
fn count(x: i64) -> i64
    requires { x >= 0 }
    ensures { result == 0 }
{
    if x == 0 {
        return 0;
    } else {
        return count(x - 1);
    }
}

#[verified]
#[total]
fn main() -> i64 {
    return count(3);
}
