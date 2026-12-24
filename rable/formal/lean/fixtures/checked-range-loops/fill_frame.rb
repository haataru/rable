#[verified] #[total]
fn fill(input:[u8;4],n:u64,v:u8)->[u8;4]
    requires {n<=4}
    ensures {forall k:u64 in 0..n {result[k]==v}}
    ensures {forall k:u64 in n..4 {result[k]==old(input)[k]}}
{
    let mut out=input;
    for i:u64 in 0..n
        invariant {forall k:u64 in 0..i {out[k]==v}}
        invariant {forall k:u64 in i..4 {out[k]==input[k]}}
    {
        out[i]=v;
    }
    return out;
}
#[verified]
fn main()->u64 ensures {result==42} {
    let source:[u8;4]=[1,2,11,12];
    let out=fill(source,2,15);
    assert(out[0]==15 && out[1]==15 && out[2]==11 && out[3]==12);
    assert(source[0]==1);
    return cast::<u64>(out[0])+cast::<u64>(out[1])+cast::<u64>(out[3]);
}
