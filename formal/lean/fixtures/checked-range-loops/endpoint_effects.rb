#[verified] #[total]
fn begin(r:&mut[u64;2],lo:u64)->u64
    requires {(*r)[0]==0 && (*r)[1]==0}
    ensures {(*r)[0]==1 && (*r)[1]==0 && result==lo}
{ (*r)[0]=1;return lo; }
#[verified] #[total]
fn finish(r:&mut[u64;2],hi:u64)->u64
    requires {(*r)[0]==1 && (*r)[1]==0}
    ensures {(*r)[0]==1 && (*r)[1]==2 && result==hi}
{ (*r)[1]=2;return hi; }

#[verified] #[total]
fn trace(lo:u64,hi:u64)->[u64;3]
    ensures {result[0]==1 && result[1]==2}
    ensures {lo>hi || result[2]==hi-lo}
    ensures {lo<=hi || result[2]==0}
{
    let mut state:[u64;2]=[0,0];
    let mut count:u64=0;
    for i:u64 in begin(&mut state,lo)..finish(&mut state,hi)
        invariant {state[0]==1 && state[1]==2}
        invariant {count==i-lo}
    {
        count=count+1;
    }
    return [state[0],state[1],count];
}
#[verified]
fn main()->u64 ensures {result==42} {
    let ordered=trace(3,6);
    let reversed=trace(6,3);
    let equal=trace(5,5);
    assert(ordered[2]==3 && reversed[2]==0 && equal[2]==0);
    return ordered[0]+ordered[1]+ordered[2]+reversed[0]+reversed[1]+equal[0]+equal[1]+30;
}
