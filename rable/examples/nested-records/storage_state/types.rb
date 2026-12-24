pub struct PageAddress { page: u64, slot: u16 }
pub struct Stamp<T> { generation: T, valid: bool }
pub struct PageMeta {
    address: PageAddress,
    used: u32,
    stamp: Stamp<u64>
}
pub struct PageCounters { writes: u32, retries: u16, dirty: bool }
pub struct PageState {
    meta: PageMeta,
    counters: PageCounters,
    active: bool
}
