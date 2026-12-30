/// Evidence for the exact published image. The modeled counts include every
/// full bounded allocator-response schedule, even schedules with unused
/// suffixes or identical return values. The all-available exit is modeled,
/// not a physical process observation or allocator trace.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClosedResourceArtifactReport {
    pub max_positive_reserve_sites: usize,
    pub modeled_histories: usize,
    pub modeled_exit_codes: Vec<u8>,
    pub modeled_events: usize,
    pub modeled_allocation_responses: usize,
    pub modeled_retired_owners: usize,
    pub modeled_return_acceptances: usize,
    pub modeled_all_available_exit: u8,
}
