use crate::config::CAP;
use crate::config::CAP_ALIAS;
use crate::types::Buffer;
use crate::types::Push4;
use crate::types::Pop4;

#[verified]
#[total]
pub fn empty() -> Buffer<u16,const CAP>
    ensures { result.head == 0 && result.count == 0 }
    ensures { forall k: u64 in 0..CAP { result.data[k] == 0 } }
{
    // Named and equivalent literal const arguments denote the same type.
    return new Buffer<u16,const 4> { data:[0,0,0,0], head:0, count:0 };
}

#[verified]
#[total]
pub fn enqueue(q:Buffer<u16,const CAP_ALIAS>, value:u16) -> Push4
    requires { q.head < CAP && q.count <= CAP }
    ensures { result.accepted == (old(q).count < CAP) }
    ensures { result.state.head == old(q).head }
    ensures { !result.accepted || result.state.count == old(q).count + 1 }
    ensures { result.accepted || result.state.count == old(q).count }
    ensures { !result.accepted ||
        (old(q).head + old(q).count < CAP && result.state.data[old(q).head + old(q).count] == value) ||
        (old(q).head + old(q).count >= CAP && result.state.data[old(q).head + old(q).count - CAP] == value) }
    ensures { forall k: u64 in 0..CAP {
        (result.accepted &&
            ((old(q).head + old(q).count < CAP && k == old(q).head + old(q).count) ||
             (old(q).head + old(q).count >= CAP && k == old(q).head + old(q).count - CAP))) ||
        result.state.data[k] == old(q).data[k]
    } }
    ensures { forall k: u64 in 0..CAP {
        k >= old(q).count ||
        (old(q).head + k < CAP && result.state.data[old(q).head + k] == old(q).data[old(q).head + k]) ||
        (old(q).head + k >= CAP && result.state.data[old(q).head + k - CAP] == old(q).data[old(q).head + k - CAP])
    } }
{
    let mut next: Buffer<u16,const CAP> = q;
    if next.count == CAP { return new Push4 { state:next, accepted:false }; }
    let mut tail: u64 = next.head + next.count;
    if tail >= CAP { tail = tail - CAP; }
    next.data[tail] = value;
    next.count = next.count + 1;
    return new Push4 { state:next, accepted:true };
}

#[verified]
#[total]
pub fn dequeue(q:Buffer<u16,const CAP>) -> Pop4
    requires { q.head < CAP && q.count <= CAP }
    ensures { result.present == (old(q).count > 0) }
    ensures { !result.present || result.value == old(q).data[old(q).head] }
    ensures { result.present || result.value == 0 }
    ensures { !result.present ||
        (old(q).head == CAP - 1 && result.state.head == 0) ||
        (old(q).head < CAP - 1 && result.state.head == old(q).head + 1) }
    ensures { result.present || result.state.head == old(q).head }
    ensures { !result.present || result.state.count + 1 == old(q).count }
    ensures { result.present || result.state.count == 0 }
    ensures { forall k: u64 in 0..CAP { result.state.data[k] == old(q).data[k] } }
    ensures { forall k: u64 in 0..CAP {
        k >= result.state.count ||
        (old(q).head + k + 1 < CAP && result.state.data[old(q).head + k + 1] == old(q).data[old(q).head + k + 1]) ||
        (old(q).head + k + 1 >= CAP && result.state.data[old(q).head + k + 1 - CAP] == old(q).data[old(q).head + k + 1 - CAP])
    } }
{
    let mut next: Buffer<u16,const CAP> = q;
    if next.count == 0 { return new Pop4 { state:next, value:0, present:false }; }
    let v: u16 = next.data[next.head];
    if next.head == CAP - 1 { next.head = 0; }
    else { next.head = next.head + 1; }
    next.count = next.count - 1;
    return new Pop4 { state:next, value:v, present:true };
}

#[verified]
#[total]
pub fn peek(q:Buffer<u16,const CAP>, offset:u64) -> u16
    requires { q.head < CAP && q.count <= CAP && offset < q.count }
    ensures {
        (old(q).head + offset < CAP && result == old(q).data[old(q).head + offset]) ||
        (old(q).head + offset >= CAP && result == old(q).data[old(q).head + offset - CAP])
    }
{
    let p:u64 = q.head + offset;
    if p < CAP { return q.data[p]; }
    return q.data[p - CAP];
}
