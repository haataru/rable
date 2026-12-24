#[verified]
#[total]
fn sum_two(a: &[i64; 4], b: &[i64; 4]) -> i64
    requires { 0 <= (*a)[0] && (*a)[0] <= 100 }
    requires { 0 <= (*b)[1] && (*b)[1] <= 100 }
    ensures { result == old(*a)[0] + old(*b)[1] }
{
    return (*a)[0] + (*b)[1];
}

#[verified]
#[total]
fn forward(r: &[i64; 4]) -> i64
    requires { 0 <= (*r)[0] && (*r)[0] <= 100 }
    requires { 0 <= (*r)[1] && (*r)[1] <= 100 }
    ensures { result == old(*r)[0] + old(*r)[1] }
{
    // One shared owner may safely be forwarded as two shared parameters.
    return sum_two(r, r);
}

#[verified]
fn main() -> i64
    ensures { result == 42 }
{
    let data: [i64; 4] = [20, 22, 3, 4];
    return forward(&data);
}
