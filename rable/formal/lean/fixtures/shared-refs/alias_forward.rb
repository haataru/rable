#[verified] #[total]
fn read_pair(a:&[i64;4],b:&[i64;4])->i64
    requires {0 <= (*a)[1] && (*a)[1] <= 100}
    requires {0 <= (*b)[3] && (*b)[3] <= 100}
    ensures {result == old(*a)[1] + old(*b)[3]}
{
    return (*a)[1] + (*b)[3];
}

#[verified] #[total]
fn forward(r:&[i64;4])->i64
    requires {0 <= (*r)[1] && (*r)[1] <= 100}
    requires {0 <= (*r)[3] && (*r)[3] <= 100}
    ensures {result == old(*r)[1] + old(*r)[3]}
{
    return read_pair(r,r);
}

#[verified]
fn main()->i64 ensures {result == 13} {
    let data:[i64;4] = [2,3,5,7];
    let r = &data;
    let sum = forward(r);
    return sum + data[1];
}
