mod types;
mod queue;
mod consumer;
use crate::types::Queue;
use crate::types::Pop;
use crate::types::Wrapped;
use crate::queue::empty;
use crate::queue::dequeue;
use crate::queue::peek;
use crate::consumer::fill;
use crate::consumer::wrap;
use crate::consumer::drain;

// The external entry accepts all representable u16 values. Both typed
// success/absence flags and the owned queue state remain private to Rable.
#[verified]
#[total]
fn exercise(first: u16) -> u64
    ensures { result == cast::<u64>(first) + 41 }
{
    let initial: Queue = empty();
    let absent: Pop = dequeue(initial);
    assert(!absent.present);
    assert(absent.value == 0);
    let original: Queue = fill(absent.state, first);
    let snapshot: Queue = original;

    let wrapped: Wrapped = wrap(original);
    assert(peek(wrapped.state, 0) == 30);
    assert(peek(wrapped.state, 1) == 40);
    assert(peek(wrapped.state, 2) == 50);
    assert(peek(wrapped.state, 3) == 60);

    let drained: Queue = drain(wrapped.state);
    assert(drained.cursor.count == 0);
    // The full earlier by-value snapshot stays logically unchanged.
    assert(peek(snapshot, 0) == first);
    assert(peek(snapshot, 1) == 20);
    assert(peek(snapshot, 2) == 30);
    assert(peek(snapshot, 3) == 40);
    return cast::<u64>(wrapped.first) + 41;
}

#[verified]
#[total]
fn main() -> u64
    ensures { result == 42 }
{
    return exercise(1);
}
