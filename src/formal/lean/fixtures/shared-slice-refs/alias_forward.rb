#[verified] #[total]
fn choose(a:&[i64],b:&[i64])->i64
    requires {1 < (*a).len() && 1 < (*b).len()}
    requires {(*a)[1] == (*b)[1]}
    ensures {result == old(*b)[1]}
{
    return (*a)[1];
}

#[verified] #[total]
fn forward(r:&[i64])->i64
    requires {1 < (*r).len()}
    ensures {result == old(*r)[1]}
{
    return choose(r,r);
}

#[verified]
fn main()->i64 ensures {result == 30} {
    let data:[i64;4] = [10,20,30,40];
    return forward(&data[1..3]);
}
