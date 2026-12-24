mod config;
use crate::config::CAPACITY as N;
use crate::config::MASK as M;

#[total]
fn read(N:u64,a:[u64;N])->u64
    requires {N<4}
    ensures {result==old(a)[N]}
{
    return a[N];
}

#[verified]
fn main()->u64 ensures {result==42} {
    let source:[u64;N]=[10,42,30,40];
    let N:u64=1;
    let copy:[u64;N]=source;
    assert(copy.len()==4);
    assert(M==9);
    return read(N,copy);
}
