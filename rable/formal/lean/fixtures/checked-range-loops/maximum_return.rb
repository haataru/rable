const MAX:u64=18446744073709551615;
#[verified] #[total]
fn count(lo:u64,hi:u64)->u64
    ensures {lo>hi || result==hi-lo}
    ensures {lo<=hi || result==0}
{
    let mut n:u64=0;
    for i:u64 in lo..hi invariant {n==i-lo} {n=n+1;}
    return n;
}
#[verified] #[total]
fn first(lo:u64,hi:u64)->u64
    ensures {lo>=hi || result==lo}
    ensures {lo<hi || result==0}
{
    for i:u64 in lo..hi {return i;}
    return 0;
}
#[verified]
fn main()->u64 ensures {result==18446744073709551614} {
    assert(count(MAX-1,MAX)==1);
    assert(count(MAX,MAX)==0 && count(MAX,MAX-1)==0);
    assert(first(MAX,MAX)==0);
    return first(MAX-1,MAX);
}
