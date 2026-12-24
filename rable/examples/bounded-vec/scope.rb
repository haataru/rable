mod collection;
use crate::collection::BoundedVec;
use crate::collection::try_push;
const N:u64=9;

#[verified]
#[total]
fn capacity<const N:u64>()->u64 ensures {result==N}{return N;}

#[verified]
#[total]
fn relay<const M:u64>()->u64 ensures {result==M}{
    return capacity::<const M>();
}

#[verified]
#[total]
fn main()->u64 ensures {result==42}{
    let N:u64=41;
    let v=new BoundedVec<u16,const 1>{cells:[0],used:0};
    let v1=try_push::<u16,const 1>(v,2);
    assert(v1.used==1);
    let one=relay::<const 1>();
    assert(one==1);
    return N+one;
}
