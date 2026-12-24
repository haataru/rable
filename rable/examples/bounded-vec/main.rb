mod collection;
use crate::collection::BoundedVec;
use crate::collection::try_push;
use crate::collection::append_one;
use crate::collection::peek;
use crate::collection::drop_last;
const CAP:u64=4;
const ALIAS:u64=2+2;

#[verified]
#[total]
fn exercise(first:u16) -> u64
    ensures {result == cast::<u64>(first)+41}
{
    let empty:BoundedVec<u16,const CAP> = new BoundedVec<u16,const 4>{cells:[0,0,0,0],used:0};
    let a=append_one::<u16,const CAP>(empty,first);
    let b=try_push::<u16,const ALIAS>(a,10);
    let c=try_push::<u16,const 4>(b,20);
    let d=try_push::<u16,const 4>(c,41);
    let denied=try_push::<u16,const 4>(d,99);
    assert(denied.used == 4);
    let first_snapshot=peek::<u16,const 4>(a,0);
    let last=peek::<u16,const 4>(denied,3);
    assert(first_snapshot==first && last==41);
    let r0=drop_last::<u16,const 4>(denied);
    let r1=drop_last::<u16,const 4>(r0);
    let r2=drop_last::<u16,const 4>(r1);
    let r3=drop_last::<u16,const 4>(r2);
    let r4=drop_last::<u16,const 4>(r3);
    assert(r4.used==0 && r4.cells[3]==41);
    assert(d.used==4 && d.cells[3]==41);
    return cast::<u64>(first_snapshot)+cast::<u64>(last);
}

#[verified]
#[total]
fn main() -> u64 ensures {result == 42}
{ return exercise(1); }
