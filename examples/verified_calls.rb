// Functions are verified with symbolic parameters. At a call site only the
// established contract of an already verified total callee may be assumed.
#[verified]
#[total]
fn increment(x: i64) -> i64
    requires { 0 <= x && x < 100 }
    ensures { result == old(x) + 1 }
{
    return x + 1;
}

#[verified]
#[total]
fn double_small(x: i64) -> i64
    requires { 0 <= x && x <= 100 }
    ensures { result == 2 * old(x) }
{
    return x * 2;
}

#[verified]
#[total]
fn pipeline(x: i64) -> i64
    requires { 0 <= x && x < 100 }
    ensures { result == 2 * (old(x) + 1) }
{
    // increment's postcondition establishes double_small's precondition.
    let stepped: i64 = increment(x);
    return double_small(stepped);
}

#[verified]
#[total]
fn main() -> i64
    ensures { result == 42 }
{
    return pipeline(20);
}
