use crate::types::Cells;
use crate::types::Cursor;
use crate::types::Queue;
use crate::types::Push;
use crate::types::Pop;

#[verified]
#[total]
pub fn empty() -> Queue
    ensures { result.cursor.head == 0 && result.cursor.count == 0 }
    ensures { forall k: u64 in 0..4 { result.storage.data[k] == 0 } }
{
    return new Queue {
        cursor: new Cursor { head: 0, count: 0 },
        storage: new Cells { data: [0, 0, 0, 0] }
    };
}

// Full is an ordinary unsuccessful outcome. A successful insertion replaces
// only its physical tail cell and preserves every already-active logical cell.
#[verified]
#[total]
pub fn enqueue(q: Queue, value: u16) -> Push
    requires { q.cursor.head < 4 && q.cursor.count <= 4 }
    ensures { result.accepted == (old(q).cursor.count < 4) }
    ensures { result.state.cursor.head == old(q).cursor.head }
    ensures { !result.accepted || result.state.cursor.count == old(q).cursor.count + 1 }
    ensures { result.accepted || result.state.cursor.count == old(q).cursor.count }
    ensures { !result.accepted || result.state.storage.data[(old(q).cursor.head + old(q).cursor.count) % 4] == value }
    ensures { forall k: u64 in 0..4 {
        (result.accepted && k == (old(q).cursor.head + old(q).cursor.count) % 4) ||
        result.state.storage.data[k] == old(q).storage.data[k]
    } }
    ensures { forall k: u64 in 0..old(q).cursor.count {
        result.state.storage.data[(result.state.cursor.head + k) % 4] ==
        old(q).storage.data[(old(q).cursor.head + k) % 4]
    } }
{
    let mut next: Queue = q;
    if next.cursor.count == 4 {
        return new Push { state: next, accepted: false };
    }
    let tail: u64 = (next.cursor.head + next.cursor.count) % 4;
    next.storage.data[tail] = value;
    next.cursor.count = next.cursor.count + 1;
    return new Push { state: next, accepted: true };
}

// Removing an active entry advances metadata but does not clear backing
// storage. An empty queue returns a distinct absent flag.
#[verified]
#[total]
pub fn dequeue(q: Queue) -> Pop
    requires { q.cursor.head < 4 && q.cursor.count <= 4 }
    ensures { result.present == (old(q).cursor.count > 0) }
    ensures { !result.present || result.value == old(q).storage.data[old(q).cursor.head] }
    ensures { result.present || result.value == 0 }
    ensures { !result.present || result.state.cursor.head == (old(q).cursor.head + 1) % 4 }
    ensures { result.present || result.state.cursor.head == old(q).cursor.head }
    ensures { !result.present || result.state.cursor.count + 1 == old(q).cursor.count }
    ensures { result.present || result.state.cursor.count == 0 }
    ensures { forall k: u64 in 0..4 { result.state.storage.data[k] == old(q).storage.data[k] } }
    ensures { forall k: u64 in 0..result.state.cursor.count {
        result.state.storage.data[(result.state.cursor.head + k) % 4] ==
        old(q).storage.data[(old(q).cursor.head + k + 1) % 4]
    } }
{
    let mut next: Queue = q;
    if next.cursor.count == 0 {
        return new Pop { state: next, value: 0, present: false };
    }
    let value: u16 = next.storage.data[next.cursor.head];
    next.cursor.head = (next.cursor.head + 1) % 4;
    next.cursor.count = next.cursor.count - 1;
    return new Pop { state: next, value: value, present: true };
}

#[verified]
#[total]
pub fn peek(q: Queue, offset: u64) -> u16
    requires { q.cursor.head < 4 && q.cursor.count <= 4 && offset < q.cursor.count }
    ensures { result == old(q).storage.data[(old(q).cursor.head + offset) % 4] }
{
    return q.storage.data[(q.cursor.head + offset) % 4];
}
