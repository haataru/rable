mod config;
mod types;
mod queue;
mod metadata;

use crate::config::CAPACITY as CAP;
use crate::config::LAST_INDEX as LAST;
use crate::types::Cells;
use crate::types::Cursor;
use crate::types::Queue;
use crate::types::Push;
use crate::types::Pop;
use crate::queue::enqueue;
use crate::queue::dequeue;
use crate::queue::peek;
use crate::metadata::header;
use crate::metadata::complement;
use crate::metadata::enabled;
use crate::metadata::shadowed;

// Same FIFO contracts as the literal-capacity artifact, with named owned
// array capacity and derived wrap bounds resolved before MIR.
#[verified]
#[total]
fn exercise(first: u16) -> u64
    ensures { result == cast::<u64>(first) + 41 }
{
    let initial: Queue = new Queue {
        storage: new Cells { data: [0, 0, 0, 0] },
        cursor: new Cursor { head: LAST, count: 0 }
    };
    let a: Push = enqueue(initial, first);
    assert(a.accepted);
    let b: Push = enqueue(a.state, 42);
    assert(b.accepted);
    assert(peek(b.state, 0) == first);
    assert(peek(b.state, 1) == 42);
    let snapshot: Queue = b.state;
    let c: Pop = dequeue(b.state);
    assert(c.present);
    assert(c.value == first);
    let d: Pop = dequeue(c.state);
    assert(d.present);
    assert(d.value == 42);
    let absent: Pop = dequeue(d.state);
    assert(!absent.present);
    assert(absent.state.cursor.count == 0);
    assert(peek(snapshot, 0) == first);
    assert(peek(snapshot, 1) == 42);

    let full: Queue = new Queue {
        storage: new Cells { data: [1, 2, 3, 4] },
        cursor: new Cursor { head: 0, count: CAP }
    };
    let rejected: Push = enqueue(full, 99);
    assert(!rejected.accepted);
    assert(rejected.state.cursor.count == CAP);
    assert(rejected.state.storage.data[LAST] == 4);
    assert(header() == 96);
    assert(complement() == 159);
    assert(enabled());
    assert(shadowed(3) == 8);
    return cast::<u64>(c.value) + 41;
}

#[verified]
#[total]
fn main() -> u64
    ensures { result == 42 }
{
    return exercise(1);
}
