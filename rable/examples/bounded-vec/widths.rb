mod collection;
use crate::collection::BoundedVec;
use crate::collection::append_one;
use crate::collection::peek;
use crate::collection::drop_last;

#[verified]
#[total]
fn main() -> u64 ensures {result == 42} {
    let v:BoundedVec<i64,const 2> = new BoundedVec<i64,const 2>{cells:[0,0],used:0};
    let v1=append_one::<i64,const 2>(v,-9223372036854775808);
    let v2=append_one::<i64,const 2>(v1,42);
    let saved=peek::<i64,const 2>(v2,0);
    assert(saved==-9223372036854775808);
    let answer=peek::<i64,const 2>(v2,1);
    let b:BoundedVec<bool,const 1> = new BoundedVec<bool,const 1>{cells:[false],used:0};
    let b1=append_one::<bool,const 1>(b,true);
    let b2=drop_last::<bool,const 1>(b1);
    let active=peek::<bool,const 1>(b1,0);
    assert(active && b2.used==0 && !b.cells[0]);
    return cast::<u64>(answer);
}
