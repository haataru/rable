//! Source-bound entry-contract evidence records shared by ordinary and
//! selected bodies. No condition emitter, authority, or wrapper dependency.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum GuardKind {
    Canonical { position: usize },
    Requires { index: usize },
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Guard {
    pub(super) kind: GuardKind,
    pub(super) start: usize,
    pub(super) end: usize,
    pub(super) failure: usize,
}
#[derive(Debug, Eq, PartialEq)]
pub(super) struct ContractEmission {
    pub(super) function: usize,
    pub(super) start: usize,
    pub(super) end: usize,
    pub(super) guards: Vec<Guard>,
}
