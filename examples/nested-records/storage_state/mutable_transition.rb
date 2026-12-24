use crate::types::Stamp;
use crate::types::PageState as State;

// A typed external-to-the-record counter produces the exact owned subrecord
// that will replace the old stamp. The scalar array owner is disjoint from
// the mutable metadata record.
#[verified]
#[total]
pub fn next_stamp(counter: &mut [u64; 1]) -> Stamp<u64>
    requires { (*counter)[0] < 18446744073709551615 }
    ensures { (*counter)[0] == old(*counter)[0] + 1 }
    ensures { result.generation == (*counter)[0] }
    ensures { result.valid }
{
    (*counter)[0] = (*counter)[0] + 1;
    return new Stamp<u64> { generation: (*counter)[0], valid: true };
}

// Advance the page generation and write count at most four times. Each
// selected field update preserves the other fields; the loop invariant states
// the complete frame because the verifier may havoc the whole mutable root.
#[verified]
#[total]
pub fn advance_batch(state: State, count: u32) -> State
    requires { count <= 4 }
    requires { state.meta.stamp.generation <= 18446744073709551615 - cast::<u64>(count) }
    requires { state.counters.writes <= 4294967295 - count }
    ensures { result.meta.address.page == old(state).meta.address.page }
    ensures { result.meta.address.slot == old(state).meta.address.slot }
    ensures { result.meta.used == old(state).meta.used }
    ensures { result.meta.stamp.generation == old(state).meta.stamp.generation + cast::<u64>(count) }
    ensures { result.meta.stamp.valid == (old(state).meta.stamp.valid || count > 0) }
    ensures { result.counters.writes == old(state).counters.writes + count }
    ensures { result.counters.retries == old(state).counters.retries }
    ensures { result.counters.dirty == (old(state).counters.dirty || count > 0) }
    ensures { result.active == old(state).active }
{
    let mut next: State = state;
    let mut i: u32 = 0;
    while i < count
        invariant { i <= count }
        invariant { next.meta.address.page == state.meta.address.page }
        invariant { next.meta.address.slot == state.meta.address.slot }
        invariant { next.meta.used == state.meta.used }
        invariant { next.meta.stamp.generation == state.meta.stamp.generation + cast::<u64>(i) }
        invariant { next.meta.stamp.valid == (state.meta.stamp.valid || i > 0) }
        invariant { next.counters.writes == state.counters.writes + i }
        invariant { next.counters.retries == state.counters.retries }
        invariant { next.counters.dirty == (state.counters.dirty || i > 0) }
        invariant { next.active == state.active }
        decreases { count - i }
    {
        // Replace an exact owned nested subrecord, then update two scalar
        // leaves at separate declaration paths.
        next.meta.stamp = new Stamp<u64> {
            valid: true,
            generation: next.meta.stamp.generation + 1
        };
        next.counters.writes = next.counters.writes + 1;
        next.counters.dirty = true;
        i = i + 1;
    }
    return next;
}
