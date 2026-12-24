#[verified] #[total]
fn swap(a:&mut [i64;1],b:&mut [i64;1])
    ensures {(*a)[0] == old(*b)[0]}
    ensures {(*b)[0] == old(*a)[0]}
{
    let temp = (*a)[0];
    (*a)[0] = (*b)[0];
    (*b)[0] = temp;
    return;
}

#[verified]
fn main()->i64 ensures {result == 72} {
    let mut a:[i64;1] = [2];
    let mut b:[i64;1] = [7];
    swap(&mut a,&mut b);
    return a[0]*10 + b[0];
}
