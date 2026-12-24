#[verified]
#[total]
fn mutate(r: &mut [i64; 1]) -> i64
    ensures { (*r)[0] == 20 }
    ensures { result == (*r)[0] }
{
    (*r)[0] = 20;
    return (*r)[0];
}

#[verified]
#[total]
fn set_from(r: &mut [i64; 1], x: i64) -> i64
    requires { x < 100 }
    ensures { (*r)[0] == x + 2 }
    ensures { result == (*r)[0] }
{
    (*r)[0] = x + 2;
    return (*r)[0];
}

#[verified]
fn main() -> i64
    ensures { result == 42 }
{
    let mut a: [i64; 1] = [1];
    let mut b: [i64; 1] = [2];
    let ignored: i64 = set_from(&mut a, mutate(&mut b));
    return a[0] + b[0];
}
