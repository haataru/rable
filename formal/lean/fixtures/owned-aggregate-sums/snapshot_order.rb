enum Reply{Empty,Value([u64;1],u64)}
#[verified] #[total]
fn change(r:&mut[u64;1])->u64
    ensures {(*r)[0]==9 && result==0}
{
    (*r)[0]=9;
    return 0;
}
#[verified]
fn main()->u64 ensures {result==9223372036854775808} {
    let mut source:[u64;1]=[9223372036854775808];
    let response:Reply=Reply::Value(source,change(&mut source));
    assert(source[0]==9);
    assert(is_variant(response,Reply::Value));
    assert(payload(response,Reply::Value,1)==0);
    return payload(response,Reply::Value,0)[0];
}
