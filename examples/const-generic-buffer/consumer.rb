use crate::types::Buffer;
use crate::types::Push4;
use crate::types::Pop4;
use crate::config::CAP as FOUR;
use crate::queue4::empty;
use crate::queue4::enqueue;
use crate::queue4::dequeue;
use crate::queue4::peek;
use crate::other_capacities::append_two;
use crate::other_capacities::fill_eight;
use crate::other_capacities::read_eight;

#[verified]
#[total]
pub fn exercise(first:u16) -> u64
    ensures { result == cast::<u64>(first) + 41 }
{
    let start:Buffer<u16,const FOUR> = empty();
    let no:Pop4 = dequeue(start);
    assert(!no.present);
    let a:Push4 = enqueue(no.state, first);
    let b:Push4 = enqueue(a.state, 10);
    let c:Push4 = enqueue(b.state, 20);
    let d:Push4 = enqueue(c.state, 30);
    assert(d.accepted);
    let full:Push4 = enqueue(d.state, 99);
    assert(!full.accepted);
    let before:Buffer<u16,const 4> = full.state;
    let removed:Pop4 = dequeue(full.state);
    assert(removed.present && removed.value == first);
    let wrap:Push4 = enqueue(removed.state, 41);
    assert(wrap.accepted);
    let p0:u16 = peek(wrap.state,0);
    let p1:u16 = peek(wrap.state,1);
    let p2:u16 = peek(wrap.state,2);
    let p3:u16 = peek(wrap.state,3);
    assert(p0 == 10 && p1 == 20 && p2 == 30 && p3 == 41);
    let r0:Pop4 = dequeue(wrap.state);
    let r1:Pop4 = dequeue(r0.state);
    let r2:Pop4 = dequeue(r1.state);
    let r3:Pop4 = dequeue(r2.state);
    assert(r0.present && r0.value == 10);
    assert(r1.present && r1.value == 20);
    assert(r2.present && r2.value == 30 && r2.state.head == 0);
    assert(r3.present && r3.value == 41 && r3.state.head == 1 && r3.state.count == 0);
    let again:Pop4 = dequeue(r3.state);
    assert(!again.present);
    let saved:u16 = peek(before,0);
    assert(saved == first);
    let small:Buffer<i16,const 2> = new Buffer<i16,const 2> {
        data:[0,-32768],head:1,count:1
    };
    let filled:Buffer<i16,const 2> = append_two(small,32767);
    assert(filled.data[0] == 32767 && filled.data[1] == -32768 && filled.count == 2);
    let large:Buffer<u16,const 8> = fill_eight(saved);
    let last:u16 = read_eight(large,7);
    return cast::<u64>(last) + cast::<u64>(p3);
}
