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

#[verified]
#[total]
fn main() -> u64
    ensures { result == 42 }
{
    let backing:[u16;3]=[1,2,3];
    let start = empty(backing);
    let a = push_front::<u16,const 3>(start,10);
    let b = push_back::<u16,const 3>(a,20);
    let full = push_front::<u16,const 3>(b,30);
    assert(full.first == 1 && full.used == 3);
    assert(full.cells[0] == 20 && full.cells[1] == 30 && full.cells[2] == 10);
    let front_denied = push_front::<u16,const 3>(full,99);
    let denied = push_back::<u16,const 3>(front_denied,100);
    assert(denied.first == 1 && denied.used == 3);
    let first = peek::<u16,const 3>(denied,0);
    let middle = peek::<u16,const 3>(denied,1);
    let last = peek::<u16,const 3>(denied,2);
    assert(is_variant(first,Option::<u16>::Some));
    assert(is_variant(middle,Option::<u16>::Some));
    assert(is_variant(last,Option::<u16>::Some));
    assert(payload(first,Option::<u16>::Some,0) == 30);
    assert(payload(middle,Option::<u16>::Some,0) == 10);
    assert(payload(last,Option::<u16>::Some,0) == 20);
    assert(is_variant(peek::<u16,const 3>(denied,3),Option::<u16>::None));
    assert(is_variant(peek::<u16,const 3>(denied,18446744073709551615),Option::<u16>::None));

    let front_removed = drop_front::<u16,const 3>(denied);
    let removed = drop_back::<u16,const 3>(front_removed);
    assert(removed.first == 2 && removed.used == 1);
    let only = peek::<u16,const 3>(removed,0);
    assert(is_variant(only,Option::<u16>::Some));
    assert(payload(only,Option::<u16>::Some,0) == 10);
    let last_removed = drop_front::<u16,const 3>(removed);
    let empty_front = drop_front::<u16,const 3>(last_removed);
    let drained = drop_back::<u16,const 3>(empty_front);
    assert(drained.first == 0 && drained.used == 0);
    assert(drained.cells[0] == 20 && drained.cells[1] == 30 && drained.cells[2] == 10);
    assert(start.first == 0 && start.used == 0 && start.cells[2] == 3);
    assert(a.first == 2 && a.used == 1 && a.cells[0] == 1);
    return 42;
}
