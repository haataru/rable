mod geometry;
mod operations;
use crate::geometry::Ring as Queue;
use crate::geometry::Ring as Alias;
use crate::geometry::CAP as N;
use crate::geometry::SAME as SAME_N;
use crate::operations::push;
use crate::operations::keep;

#[verified]
fn main()->u64 ensures {result==42} {
    let source:Queue<u64,const N> = new Alias<u64,const 4>{data:[0,0,0,0],head:3,count:0};
    let N:u64=1;
    let saved:Alias<u64,const N> = source;
    assert(saved.data.len()==4 && N==1);
    let first=push(saved,11);
    let second:Queue<u64,const SAME_N> = keep::<u64>(push(first,31));
    assert(second.count==2 && source.count==0);
    return second.data[3]+second.data[0];
}
