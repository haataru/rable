mod collection;
use crate::collection::BoundedVec;
use crate::collection::try_push;
use crate::collection::peek;
use crate::collection::drop_last;

#[verified]
#[total]
fn main()->u64 ensures {result==42} {
    let v=new BoundedVec<u16,const 29>{cells:[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28],used:28};
    let appended=try_push::<u16,const 29>(v,42);
    let denied=try_push::<u16,const 29>(appended,99);
    assert(denied.used==29 && denied.cells[27]==27 && v.cells[28]==28);
    let last=peek::<u16,const 29>(denied,28);
    let removed=drop_last::<u16,const 29>(denied);
    assert(removed.used==28 && removed.cells[28]==42);
    return cast::<u64>(last);
}
