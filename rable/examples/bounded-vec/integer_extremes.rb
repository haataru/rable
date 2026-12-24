mod collection;
use crate::collection::BoundedVec;
use crate::collection::try_push;
use crate::collection::peek;
use crate::collection::drop_last;

#[verified]
#[total]
fn main() -> u64 ensures {result == 18446744073709551615} {
    let a0=new BoundedVec<i8,const 1>{cells:[0],used:0};
    let a1=try_push::<i8,const 1>(a0,-128);
    let a2=try_push::<i8,const 1>(a1,0);
    let aval=peek::<i8,const 1>(a2,0);
    let a3=drop_last::<i8,const 1>(a2);
    assert(aval==-128 && a3.used==0 && a0.cells[0]==0);
    let b0=new BoundedVec<u8,const 1>{cells:[0],used:0};
    let b1=try_push::<u8,const 1>(b0,255);
    let b2=try_push::<u8,const 1>(b1,0);
    let bval=peek::<u8,const 1>(b2,0);
    let b3=drop_last::<u8,const 1>(b2);
    assert(bval==255 && b3.used==0 && b0.cells[0]==0);
    let c0=new BoundedVec<i16,const 1>{cells:[0],used:0};
    let c1=try_push::<i16,const 1>(c0,-32768);
    let c2=try_push::<i16,const 1>(c1,0);
    let cval=peek::<i16,const 1>(c2,0);
    let c3=drop_last::<i16,const 1>(c2);
    assert(cval==-32768 && c3.used==0 && c0.cells[0]==0);
    let d0=new BoundedVec<i32,const 1>{cells:[0],used:0};
    let d1=try_push::<i32,const 1>(d0,-2147483648);
    let d2=try_push::<i32,const 1>(d1,0);
    let dval=peek::<i32,const 1>(d2,0);
    let d3=drop_last::<i32,const 1>(d2);
    assert(dval==-2147483648 && d3.used==0 && d0.cells[0]==0);
    let e0=new BoundedVec<u32,const 1>{cells:[0],used:0};
    let e1=try_push::<u32,const 1>(e0,4294967295);
    let e2=try_push::<u32,const 1>(e1,0);
    let eval=peek::<u32,const 1>(e2,0);
    let e3=drop_last::<u32,const 1>(e2);
    assert(eval==4294967295 && e3.used==0 && e0.cells[0]==0);
    let v=new BoundedVec<u64,const 2>{cells:[0,0],used:1};
    let full=try_push::<u64,const 2>(v,18446744073709551615);
    let denied=try_push::<u64,const 2>(full,1);
    let max_value=peek::<u64,const 2>(denied,1);
    let dropped=drop_last::<u64,const 2>(denied);
    assert(dropped.used==1 && dropped.cells[1]==18446744073709551615);
    return max_value;
}
