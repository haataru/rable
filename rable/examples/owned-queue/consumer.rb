use crate::types::Queue;
use crate::types::Push;
use crate::types::Pop;
use crate::types::Wrapped;
use crate::queue::enqueue;
use crate::queue::dequeue;

#[verified]
#[total]
pub fn fill(initial: Queue, first: u16) -> Queue
    requires { initial.cursor.head == 0 && initial.cursor.count == 0 }
    ensures { result.cursor.head == 0 && result.cursor.count == 4 }
    ensures { result.storage.data[0] == first }
    ensures { result.storage.data[1] == 20 }
    ensures { result.storage.data[2] == 30 }
    ensures { result.storage.data[3] == 40 }
{
    let a: Push = enqueue(initial, first);
    assert(a.accepted);
    let b: Push = enqueue(a.state, 20);
    assert(b.accepted);
    let c: Push = enqueue(b.state, 30);
    assert(c.accepted);
    let d: Push = enqueue(c.state, 40);
    assert(d.accepted);
    // A fifth element must not overwrite an active cell.
    let rejected: Push = enqueue(d.state, 99);
    assert(!rejected.accepted);
    return rejected.state;
}

#[verified]
#[total]
pub fn wrap(initial: Queue) -> Wrapped
    requires { initial.cursor.head == 0 && initial.cursor.count == 4 }
    requires { initial.storage.data[1] == 20 && initial.storage.data[2] == 30 && initial.storage.data[3] == 40 }
    ensures { result.first == old(initial).storage.data[0] }
    ensures { result.state.cursor.head == 2 && result.state.cursor.count == 4 }
    ensures { result.state.storage.data[0] == 50 }
    ensures { result.state.storage.data[1] == 60 }
    ensures { result.state.storage.data[2] == 30 }
    ensures { result.state.storage.data[3] == 40 }
{
    let a: Pop = dequeue(initial);
    assert(a.present);
    let b: Pop = dequeue(a.state);
    assert(b.present);
    assert(b.value == 20);
    let c: Push = enqueue(b.state, 50);
    assert(c.accepted);
    let d: Push = enqueue(c.state, 60);
    assert(d.accepted);
    return new Wrapped { state: d.state, first: a.value };
}

#[verified]
#[total]
pub fn drain(initial: Queue) -> Queue
    requires { initial.cursor.head == 2 && initial.cursor.count == 4 }
    requires { initial.storage.data[0] == 50 && initial.storage.data[1] == 60 }
    requires { initial.storage.data[2] == 30 && initial.storage.data[3] == 40 }
    ensures { result.cursor.head == 2 && result.cursor.count == 0 }
    ensures { forall k: u64 in 0..4 { result.storage.data[k] == old(initial).storage.data[k] } }
{
    let a: Pop = dequeue(initial);
    assert(a.present);
    assert(a.value == 30);
    let b: Pop = dequeue(a.state);
    assert(b.present);
    assert(b.value == 40);
    let c: Pop = dequeue(b.state);
    assert(c.present);
    assert(c.value == 50);
    let d: Pop = dequeue(c.state);
    assert(d.present);
    assert(d.value == 60);
    let absent: Pop = dequeue(d.state);
    assert(!absent.present);
    assert(absent.value == 0);
    return absent.state;
}
