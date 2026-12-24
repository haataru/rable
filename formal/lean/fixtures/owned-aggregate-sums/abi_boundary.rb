enum Reply{Hold([u64;30])}
#[verified] #[total]
fn pass(r:Reply)->Reply
    ensures {is_variant(result,Reply::Hold)}
    ensures {payload(result,Reply::Hold,0)[29]==payload(old(r),Reply::Hold,0)[29]}
{
    return r;
}
#[verified]
fn main()->u64 ensures {result==42} {
    let r:Reply=Reply::Hold([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,42]);
    return payload(pass(r),Reply::Hold,0)[29];
}
