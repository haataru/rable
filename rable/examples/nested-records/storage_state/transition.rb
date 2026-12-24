use crate::types::PageAddress;
use crate::types::Stamp;
use crate::types::PageMeta;
use crate::types::PageCounters;
use crate::types::PageState as State;

#[verified]
#[total]
fn refresh(meta: PageMeta, used: u32) -> PageMeta
    requires { used <= 4096 && meta.stamp.generation < 18446744073709551615 }
    ensures { result.address.page == old(meta).address.page }
    ensures { result.address.slot == old(meta).address.slot }
    ensures { result.used == used }
    ensures { result.stamp.generation == old(meta).stamp.generation + 1 }
    ensures { result.stamp.valid }
{
    return new PageMeta {
        stamp: new Stamp<u64> { valid: true, generation: meta.stamp.generation + 1 },
        used: used,
        address: meta.address
    };
}

// Record arguments and results are deep owned values. More than six ABI
// words cross this call, including an independently copied result record.
#[verified]
#[total]
pub fn commit(state: State, used: u32) -> State
    requires { state.active && used <= 4096 }
    requires { state.meta.stamp.generation < 18446744073709551615 }
    requires { state.counters.writes < 4294967295 }
    ensures { result.meta.address.page == old(state).meta.address.page }
    ensures { result.meta.address.slot == old(state).meta.address.slot }
    ensures { result.meta.used == used }
    ensures { result.meta.stamp.generation == old(state).meta.stamp.generation + 1 }
    ensures { result.meta.stamp.valid }
    ensures { result.counters.writes == old(state).counters.writes + 1 }
    ensures { result.counters.retries == old(state).counters.retries }
    ensures { result.counters.dirty }
    ensures { result.active == old(state).active }
{
    let meta: PageMeta = refresh(state.meta, used);
    return new State {
        active: state.active,
        counters: new PageCounters {
            dirty: true,
            retries: state.counters.retries,
            writes: state.counters.writes + 1
        },
        meta: meta
    };
}

#[verified]
#[total]
pub fn address_of(state: State) -> PageAddress
    ensures { result.page == old(state).meta.address.page }
    ensures { result.slot == old(state).meta.address.slot }
{
    return state.meta.address;
}
