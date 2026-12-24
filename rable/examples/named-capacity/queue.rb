use crate::config::CAPACITY as CAP;
use crate::config::LAST_INDEX as LAST;
use crate::types::Cells;
use crate::types::Cursor;
use crate::types::Queue;
use crate::types::Push;
use crate::types::Pop;

#[verified]
#[total]
pub fn empty() -> Queue
    ensures { result.cursor.head == 0 && result.cursor.count == 0 }
    ensures { forall k: u64 in 0..CAP { result.storage.data[k] == 0 } }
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
    requires { q.cursor.head < CAP && q.cursor.count <= CAP }
    ensures { result.accepted == (old(q).cursor.count < CAP) }
    ensures { result.state.cursor.head == old(q).cursor.head }
    ensures { !result.accepted || result.state.cursor.count == old(q).cursor.count + 1 }
    ensures { result.accepted || result.state.cursor.count == old(q).cursor.count }
    ensures { !result.accepted ||
        (old(q).cursor.head + old(q).cursor.count < CAP &&
         result.state.storage.data[old(q).cursor.head + old(q).cursor.count] == value) ||
        (old(q).cursor.head + old(q).cursor.count >= CAP &&
         result.state.storage.data[old(q).cursor.head + old(q).cursor.count - CAP] == value)
    }
    ensures { forall k: u64 in 0..CAP {
        (result.accepted &&
            ((old(q).cursor.head + old(q).cursor.count < CAP && k == old(q).cursor.head + old(q).cursor.count) ||
             (old(q).cursor.head + old(q).cursor.count >= CAP && k == old(q).cursor.head + old(q).cursor.count - CAP))) ||
        result.state.storage.data[k] == old(q).storage.data[k]
    } }
    // With head unchanged, the exact old logical prefix is preserved.
    // The guarded two-branch wrap is equivalent to modulo capacity under the head/count bounds.
    ensures { forall k: u64 in 0..CAP {
        k >= old(q).cursor.count ||
        (old(q).cursor.head + k < CAP &&
         result.state.storage.data[old(q).cursor.head + k] == old(q).storage.data[old(q).cursor.head + k]) ||
        (old(q).cursor.head + k >= CAP &&
         result.state.storage.data[old(q).cursor.head + k - CAP] == old(q).storage.data[old(q).cursor.head + k - CAP])
    } }
{
    let mut next: Queue = q;
    if next.cursor.count == CAP {
        return new Push { state: next, accepted: false };
    }
    let mut tail: u64 = next.cursor.head + next.cursor.count;
    if tail >= CAP { tail = tail - CAP; }
    next.storage.data[tail] = value;
    next.cursor.count = next.cursor.count + 1;
    return new Push { state: next, accepted: true };
}

// Removing an active entry advances metadata but does not clear backing
// storage. An empty queue returns a distinct absent flag.
#[verified]
#[total]
pub fn dequeue(q: Queue) -> Pop
    requires { q.cursor.head < CAP && q.cursor.count <= CAP }
    ensures { result.present == (old(q).cursor.count > 0) }
    ensures { !result.present || result.value == old(q).storage.data[old(q).cursor.head] }
    ensures { result.present || result.value == 0 }
    ensures { !result.present ||
        (old(q).cursor.head == LAST && result.state.cursor.head == 0) ||
        (old(q).cursor.head < LAST && result.state.cursor.head == old(q).cursor.head + 1)
    }
    ensures { result.present || result.state.cursor.head == old(q).cursor.head }
    ensures { !result.present || result.state.cursor.count + 1 == old(q).cursor.count }
    ensures { result.present || result.state.cursor.count == 0 }
    ensures { forall k: u64 in 0..CAP { result.state.storage.data[k] == old(q).storage.data[k] } }
    // The advanced head maps each new logical offset to the old suffix
    // offset k+1. The physical cell in that mapping is exactly preserved.
    ensures { forall k: u64 in 0..CAP {
        k >= result.state.cursor.count ||
        (old(q).cursor.head + k + 1 < CAP &&
         result.state.storage.data[old(q).cursor.head + k + 1] == old(q).storage.data[old(q).cursor.head + k + 1]) ||
        (old(q).cursor.head + k + 1 >= CAP &&
         result.state.storage.data[old(q).cursor.head + k + 1 - CAP] == old(q).storage.data[old(q).cursor.head + k + 1 - CAP])
    } }
{
    let mut next: Queue = q;
    if next.cursor.count == 0 {
        return new Pop { state: next, value: 0, present: false };
    }
    let value: u16 = next.storage.data[next.cursor.head];
    if next.cursor.head == LAST {
        next.cursor.head = 0;
    } else {
        next.cursor.head = next.cursor.head + 1;
    }
    next.cursor.count = next.cursor.count - 1;
    return new Pop { state: next, value: value, present: true };
}

#[verified]
#[total]
pub fn peek(q: Queue, offset: u64) -> u16
    requires { q.cursor.head < CAP && q.cursor.count <= CAP && offset < q.cursor.count }
    ensures {
        (old(q).cursor.head + offset < CAP && result == old(q).storage.data[old(q).cursor.head + offset]) ||
        (old(q).cursor.head + offset >= CAP && result == old(q).storage.data[old(q).cursor.head + offset - CAP])
    }
{
    let physical: u64 = q.cursor.head + offset;
    if physical < CAP {
        return q.storage.data[physical];
    }
    return q.storage.data[physical - CAP];
}
