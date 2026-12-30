//! Source-bound entry-contract evidence records shared by ordinary and
//! selected bodies. No condition emitter, authority, or wrapper dependency.
#[cfg(any(test, feature = "own-o0-line-model"))]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum GuardKind {
    Canonical { position: usize },
    Requires { index: usize },
}
#[cfg(any(test, feature = "own-o0-line-model"))]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Guard {
    pub(super) kind: GuardKind,
    pub(super) start: usize,
    pub(super) end: usize,
    pub(super) failure: usize,
}
#[cfg(not(any(test, feature = "own-o0-line-model")))]
#[derive(Debug, Eq, PartialEq)]
pub(super) enum Guard {}
#[derive(Debug, Eq, PartialEq)]
pub(super) struct ContractEmission {
    pub(super) function: usize,
    pub(super) start: usize,
    pub(super) end: usize,
    pub(super) guards: Vec<Guard>,
}
