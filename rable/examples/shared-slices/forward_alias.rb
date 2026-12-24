#[verified]
#[total]
fn sum_first(a: &[i64], b: &[i64]) -> i64
    requires { (*a).len() > 0 && (*b).len() > 0 }
    requires { 0 <= (*a)[0] && (*a)[0] <= 100 }
    requires { 0 <= (*b)[0] && (*b)[0] <= 100 }
    ensures { result == old(*a)[0] + old(*b)[0] }
{
    return (*a)[0] + (*b)[0];
}

#[verified]
#[total]
fn forward(r: &[i64]) -> i64
    requires { (*r).len() > 0 }
    requires { 0 <= (*r)[0] && (*r)[0] <= 100 }
    ensures { result == old(*r)[0] * 2 }
{
    return sum_first(r,r);
}

#[verified]
fn main() -> i64
    ensures { result == 42 }
{
    let data: [i64; 4] = [1, 21, 33, 99];
    return forward(&data[1..3]);
}
