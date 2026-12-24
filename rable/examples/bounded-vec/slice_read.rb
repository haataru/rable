mod collection;
use crate::collection::BoundedVec;

#[verified]
#[total]
fn nth<T,const I:u64>(view:&[T])->T
    requires {I < (*view).len()}
    ensures {result == old(*view)[I]}
{
    return (*view)[I];
}

#[verified]
#[total]
fn read_prefix<T,const N:u64,const I:u64>(v:BoundedVec<T,const N>)->T
    requires {I < v.used && v.used <= N}
    ensures {result == old(v).cells[I]}
{
    // Borrow a separate by-value snapshot of the backing array. Direct
    // slice borrow of a record field and shared subslice reborrow are
    // separate language admission features.
    let cells:[T;N] = v.cells;
    return nth::<T,const I>(&cells[0..v.used]);
}

#[verified]
#[total]
fn empty_len<T,const N:u64>(view:&[T])->u64
    requires {(*view).len()==N}
    ensures {result==N}
{
    return (*view).len();
}

#[verified]
#[total]
fn main()->u64 ensures {result==42}{
    let v=new BoundedVec<u16,const 4>{cells:[21,42,99,100],used:2};
    let a=read_prefix::<u16,const 4,const 1>(v);
    let b=new BoundedVec<i64,const 2>{cells:[-9,42],used:2};
    let c=read_prefix::<i64,const 2,const 0>(b);
    assert(c==-9);
    let empty:[bool;0]=[];
    let n=empty_len::<bool,const 0>(&empty[0..0]);
    assert(n==0);
    return cast::<u64>(a);
}
