//! Backend-neutral report for the original bounded heap-map profile.
/// Bounded exact finite model evidence for an emitted one-frame heap map.
/// This does not claim complete OS/allocator refinement or generated host
/// execution during compilation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HeapMapArtifactReport {
    pub typed: bool,
    pub max_table_slots: u64,
    pub max_positive_reserve_sites: usize,
    pub modeled_full_histories: usize,
    pub modeled_short_complete: usize,
    pub modeled_short_incomplete: usize,
    pub modeled_normal_status: u8,
    pub modeled_exit_codes: Vec<u8>,
}
