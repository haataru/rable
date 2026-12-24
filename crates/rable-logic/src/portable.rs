//! Untrusted evidence structures for a portable independently replayed
//! linear proof. A value of any type here is not an admission capability.
//! The checker must regenerate the program's actual proof obligations.
use crate::linear::Certificate;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum QueryEvidence {
    Unsat(Certificate),
    Sat(Vec<(String, String)>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PortableQuery {
    pub id: usize,
    pub function: String,
    pub obligation: String,
    /// Exact base SMT-LIB query, excluding follow-up model retrieval.
    pub query: String,
    pub evidence: QueryEvidence,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PortableProof {
    /// Exact canonical typed MIR bytes, not a deserialized admission token.
    pub program: Vec<u8>,
    pub queries: Vec<PortableQuery>,
}

pub const MAX_PORTABLE_QUERIES: usize = 8192;
pub const MAX_PORTABLE_BYTES: usize = 64 * 1024 * 1024;
pub const MAX_PORTABLE_MULTIPLIERS: usize = 1_000_000;
