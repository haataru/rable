// A caller must not be admitted merely by trusting a callee's annotation.
#[verified]
#[total]
fn answer(x: i64) -> i64
    requires { x == 0 }
    ensures { result == 42 }
{
    return 17;
}

#[verified]
#[total]
fn main() -> i64
    ensures { result == 42 }
{
    return answer(0);
}
