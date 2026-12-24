#[verified] #[total]
fn last(r:&[i64;20])->i64
    ensures {result == old(*r)[19]}
{
    assert((*r).len() == 20);
    return (*r)[19];
}

#[verified]
fn main()->i64 ensures {result == 20} {
    let data:[i64;20] = [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20];
    return last(&data);
}
