//! Independently checked certificates for a strict linear-integer SMT fragment.
//! No SMT solver calls are made here. Unsupported formulas fail closed.
mod check;
mod model;
pub use model::check_query_model;
mod normalize;
mod parse;
mod search;
use std::collections::BTreeMap;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LinearError {
    Unsupported(String),
    ResourceLimit(String),
    NotCertified(String),
    InvalidCertificate(String),
}
impl std::fmt::Display for LinearError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let (kind, message) = match self {
            Self::Unsupported(s) => ("unsupported linear formula", s),
            Self::ResourceLimit(s) => ("linear resource limit", s),
            Self::NotCertified(s) => ("no linear certificate", s),
            Self::InvalidCertificate(s) => ("invalid linear certificate", s),
        };
        write!(f, "{kind}: {message}")
    }
}
impl std::error::Error for LinearError {}
pub type LResult<T> = Result<T, LinearError>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Sort {
    Int,
    Bool,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum SExpr {
    Atom(String),
    List(Vec<SExpr>),
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Script {
    pub(crate) variables: BTreeMap<String, Sort>,
    pub(crate) assertions: Vec<SExpr>,
}
/// An inequality `sum(coefficients[var] * var) <= rhs`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Row {
    pub(crate) coefficients: BTreeMap<String, i128>,
    pub(crate) rhs: i128,
}
/// Multipliers are positive integers, indexed into a canonical branch's rows.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BranchCertificate {
    pub multipliers: Vec<(usize, i128)>,
}
/// One contradiction certificate for every normal-form branch, in order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Certificate {
    pub branches: Vec<BranchCertificate>,
}
pub(crate) const MAX_BRANCHES: usize = 256;
pub(crate) const MAX_ROWS: usize = 1024;
pub(crate) const MAX_VARIABLES: usize = 512;

/// Produce and independently check a contradiction certificate for a query.
pub fn certify_query(query: &str) -> LResult<Certificate> {
    let rows = normalize::normalize(&parse::parse_script(query)?)?;
    let certificate = search::generate(&rows)?;
    check::check(&rows, &certificate)?;
    Ok(certificate)
}
/// Reparse the exact query and verify untrusted supplied multipliers.
pub fn check_query_certificate(query: &str, certificate: &Certificate) -> LResult<()> {
    let rows = normalize::normalize(&parse::parse_script(query)?)?;
    check::check(&rows, certificate)
}
