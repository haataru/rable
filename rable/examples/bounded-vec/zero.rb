mod collection;
use crate::collection::BoundedVec;
use crate::collection::try_push;
use crate::collection::drop_last;

#[verified]
#[total]
fn main() -> u64 ensures {result == 42} {
    let empty:BoundedVec<u16,const 0> = new BoundedVec<u16,const 0>{cells:[],used:0};
    let denied=try_push::<u16,const 0>(empty,7);
    let dropped=drop_last::<u16,const 0>(denied);
    assert(dropped.used == 0 && empty.used == 0);
    return 42;
}
