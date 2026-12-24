// Proof-only record-valued deque with ghost structural equality.
mod outcome;
mod bounded_deque;
use crate::outcome::Option;
use crate::bounded_deque::BoundedDeque;
use crate::bounded_deque::empty;
use crate::bounded_deque::push_back;
use crate::bounded_deque::push_front;
use crate::bounded_deque::peek;
use crate::bounded_deque::drop_front;
use crate::bounded_deque::drop_back;

struct Meta {
    stamp:u16,
    flags:[bool;2]
}
struct Entry {
    meta:Meta,
    delta:i16,
    bytes:[u8;2]
}

// Structural equality is a ghost fact only. The executable comparator
// explicitly compares every scalar leaf; no runtime product equality.
#[verified]
#[total]
fn same_entry(left:Entry,right:Entry) -> bool
    ensures { result == (old(left) == old(right)) }
{
    return left.meta.stamp == right.meta.stamp &&
           left.meta.flags[0] == right.meta.flags[0] &&
           left.meta.flags[1] == right.meta.flags[1] &&
           left.delta == right.delta &&
           left.bytes[0] == right.bytes[0] &&
           left.bytes[1] == right.bytes[1];
}

#[verified]
#[total]
fn entry(stamp:u16, flag0:bool, flag1:bool, delta:i16, b0:u8, b1:u8) -> Entry
    ensures { result.meta.stamp == stamp && result.meta.flags[0] == flag0 &&
              result.meta.flags[1] == flag1 && result.delta == delta &&
              result.bytes[0] == b0 && result.bytes[1] == b1 }
{
    return new Entry { meta:new Meta { stamp:stamp, flags:[flag0,flag1] },
                       delta:delta, bytes:[b0,b1] };
}

#[verified]
#[total]
fn matches_item(item:Option<Entry>, expected:Entry) -> bool
    ensures { result == (is_variant(item,Option::<Entry>::Some) &&
                         payload(item,Option::<Entry>::Some,0) == expected) }
{
    match item {
        Option::<Entry>::None => { return false; },
        Option::<Entry>::Some(value) => { return same_entry(value,expected); },
    }
}

#[verified]
#[total]
fn main() -> u64
    ensures { result == 42 }
{
    let stale0 = entry(0,false,false,-32768,0,255);
    let stale1 = entry(65535,true,false,32767,1,2);
    let stale2 = entry(17,false,true,-10,254,3);
    let x = entry(10,true,true,-32768,0,7);
    let y = entry(20,false,true,32767,255,0);
    let z = entry(30,true,false,5,13,37);

    let start = empty::<Entry,const 3>([stale0,stale1,stale2]);
    let a = push_back::<Entry,const 3>(start,x);
    let b = push_front::<Entry,const 3>(a,y);
    let full = push_back::<Entry,const 3>(b,z);
    assert(full.first == 2 && full.used == 3);
    assert(same_entry(full.cells[0],x));
    assert(same_entry(full.cells[1],z));
    assert(same_entry(full.cells[2],y));

    let front_denied = push_front::<Entry,const 3>(full,stale0);
    let denied = push_back::<Entry,const 3>(front_denied,stale1);
    assert(denied.first == 2 && denied.used == 3);
    assert(same_entry(denied.cells[0],x));
    assert(same_entry(denied.cells[1],z));
    assert(same_entry(denied.cells[2],y));
    assert(matches_item(peek::<Entry,const 3>(denied,0),y));
    assert(matches_item(peek::<Entry,const 3>(denied,1),x));
    assert(matches_item(peek::<Entry,const 3>(denied,2),z));
    assert(is_variant(peek::<Entry,const 3>(denied,3),Option::<Entry>::None));
    assert(is_variant(peek::<Entry,const 3>(denied,18446744073709551615),Option::<Entry>::None));

    let front_removed = drop_front::<Entry,const 3>(denied);
    let removed = drop_back::<Entry,const 3>(front_removed);
    assert(removed.first == 0 && removed.used == 1);
    assert(same_entry(removed.cells[0],x));
    assert(same_entry(removed.cells[1],z));
    assert(same_entry(removed.cells[2],y));
    assert(matches_item(peek::<Entry,const 3>(removed,0),x));

    // Mutate a new owned copy at nested array leaves, leaving the
    // earlier value x and all deque snapshots unchanged.
    let mut changed:Entry = x;
    changed.meta.flags[1] = false;
    changed.bytes[0] = 255;
    assert(!same_entry(changed,x));
    let reused = push_front::<Entry,const 3>(removed,changed);
    assert(reused.first == 2 && reused.used == 2);
    assert(matches_item(peek::<Entry,const 3>(reused,0),changed));
    assert(matches_item(peek::<Entry,const 3>(reused,1),x));
    assert(same_entry(reused.cells[0],x));
    assert(same_entry(reused.cells[1],z));
    assert(same_entry(reused.cells[2],changed));

    let rear_removed = drop_back::<Entry,const 3>(reused);
    let drained = drop_front::<Entry,const 3>(rear_removed);
    let empty_again = drop_back::<Entry,const 3>(drained);
    assert(empty_again.first == 0 && empty_again.used == 0);
    assert(same_entry(empty_again.cells[0],x));
    assert(same_entry(empty_again.cells[1],z));
    assert(same_entry(empty_again.cells[2],changed));
    assert(same_entry(start.cells[0],stale0));
    assert(same_entry(start.cells[1],stale1));
    assert(same_entry(start.cells[2],stale2));
    assert(same_entry(a.cells[0],x));
    assert(same_entry(a.cells[1],stale1));
    assert(same_entry(a.cells[2],stale2));
    return 42;
}
