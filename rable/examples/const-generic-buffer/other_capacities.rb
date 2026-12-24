use crate::types::Buffer;
use crate::config::SMALL;
use crate::config::LARGE as EIGHT;

// Small staging queue: overwrite only its unused tail during insertion.
#[verified]
#[total]
pub fn append_two(q:Buffer<i16,const SMALL>,v:i16) -> Buffer<i16,const 2>
    requires { q.head < SMALL && q.count < SMALL }
    ensures { result.head == old(q).head && result.count == old(q).count + 1 }
    ensures {
        (old(q).head + old(q).count < SMALL && result.data[old(q).head + old(q).count] == v) ||
        (old(q).head + old(q).count >= SMALL && result.data[old(q).head + old(q).count - SMALL] == v)
    }
    ensures { forall k:u64 in 0..SMALL {
        (old(q).head + old(q).count < SMALL && k == old(q).head + old(q).count) ||
        (old(q).head + old(q).count >= SMALL && k == old(q).head + old(q).count - SMALL) ||
        result.data[k] == old(q).data[k]
    } }
{
    let mut next:Buffer<i16,const SMALL> = q;
    let mut p:u64 = next.head + next.count;
    if p >= SMALL { p = p - SMALL; }
    next.data[p] = v;
    next.count = next.count + 1;
    return next;
}

// Bulk staging buffer fills a bounded eight-cell batch.
#[verified]
#[total]
pub fn fill_eight(v:u16) -> Buffer<u16,const EIGHT>
    ensures { result.head == 0 && result.count == EIGHT }
    ensures { forall k:u64 in 0..EIGHT { result.data[k] == v } }
{
    let mut b:Buffer<u16,const 8> = new Buffer<u16,const 8> {
        data:[0,0,0,0,0,0,0,0], head:0, count:0
    };
    let mut i:u64 = 0;
    while i < EIGHT
        invariant { i <= EIGHT && b.head == 0 && b.count == i }
        invariant { forall k:u64 in 0..EIGHT { k >= i || b.data[k] == v } }
        decreases { EIGHT - i }
    {
        b.data[i] = v;
        i = i + 1;
        b.count = i;
    }
    return b;
}

#[verified]
#[total]
pub fn read_eight(q:Buffer<u16,const EIGHT>, offset:u64) -> u16
    requires { q.head < EIGHT && q.count <= EIGHT && offset < q.count }
    ensures {
        (old(q).head + offset < EIGHT && result == old(q).data[old(q).head + offset]) ||
        (old(q).head + offset >= EIGHT && result == old(q).data[old(q).head + offset - EIGHT])
    }
{
    let p:u64 = q.head + offset;
    if p < EIGHT { return q.data[p]; }
    return q.data[p - EIGHT];
}
