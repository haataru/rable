#[verified]
#[total]
fn first(r: &[i64]) -> i64
    requires { (*r).len() > 0 }
    ensures { result == old(*r)[0] }
{
    return (*r)[0];
}
#[verified]
#[total]
fn boot_value() -> i64
    ensures { result == 42 }
{
    let data: [i64; 4] = [1,2,42,4];
    return first(&data[2..4]);
}
