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

use crate::{
    Report, VerifiedProgram,
    linear::{self, LResult, LinearError},
    solver::{self, Answer},
};
use rable_mir::Program;
use std::collections::BTreeMap;

fn limit(why: &str) -> LinearError {
    LinearError::ResourceLimit(why.into())
}
fn invalid(why: &str) -> LinearError {
    LinearError::InvalidCertificate(why.into())
}

struct Budget {
    bytes: usize,
    multipliers: usize,
}
impl Budget {
    fn new(program_bytes: usize) -> LResult<Self> {
        let mut b = Self {
            bytes: 0,
            multipliers: 0,
        };
        b.charge(program_bytes)?;
        // Fixed framing and program/query vector lengths.
        b.charge(32)?;
        Ok(b)
    }
    fn charge(&mut self, n: usize) -> LResult<()> {
        self.bytes = self
            .bytes
            .checked_add(n)
            .filter(|n| *n <= MAX_PORTABLE_BYTES)
            .ok_or_else(|| limit("portable proof aggregate byte budget"))?;
        Ok(())
    }
    fn metadata(&mut self, function: &str, obligation: &str, query: &str) -> LResult<()> {
        // Conservative bound covers record framing, strings and evidence
        // tag; the serialized envelope applies its own exact byte limit.
        self.charge(64)?;
        self.charge(function.len())?;
        self.charge(obligation.len())?;
        self.charge(query.len())
    }
    fn evidence(&mut self, evidence: &QueryEvidence) -> LResult<()> {
        match evidence {
            QueryEvidence::Sat(values) => {
                if values.len() > linear::MAX_VARIABLES {
                    return Err(limit("portable SAT variable count"));
                }
                self.charge(8)?;
                for (name, value) in values {
                    self.charge(16)?;
                    self.charge(name.len())?;
                    self.charge(value.len())?;
                }
                if values.windows(2).any(|pair| pair[0].0 >= pair[1].0) {
                    return Err(invalid(
                        "portable SAT names must be strictly sorted and unique",
                    ));
                }
            }
            QueryEvidence::Unsat(cert) => {
                if cert.branches.len() > linear::MAX_BRANCHES {
                    return Err(limit("portable UNSAT branch count"));
                }
                self.charge(8)?;
                for branch in &cert.branches {
                    if branch.multipliers.len() > linear::MAX_ROWS {
                        return Err(limit("portable UNSAT row multiplier count"));
                    }
                    self.charge(8)?;
                    let n = branch.multipliers.len();
                    self.multipliers = self
                        .multipliers
                        .checked_add(n)
                        .filter(|n| *n <= MAX_PORTABLE_MULTIPLIERS)
                        .ok_or_else(|| limit("portable proof aggregate multiplier budget"))?;
                    self.charge(
                        n.checked_mul(24)
                            .ok_or_else(|| limit("portable multiplier bytes"))?,
                    )?;
                }
            }
        }
        Ok(())
    }
}
enum Mode<'a> {
    Generate(Vec<PortableQuery>),
    Replay {
        queries: &'a [PortableQuery],
        next: usize,
    },
}
/// Private answer provider for the exact existing VC traversal. Generation
/// may ask Z3 for candidates; replay's match arm never calls a solver.
pub(super) struct Oracle<'a> {
    mode: Mode<'a>,
    budget: Budget,
    failure: Option<LinearError>,
}
impl Oracle<'_> {
    pub(super) fn fail(&mut self, error: LinearError) {
        if self.failure.is_none() {
            self.failure = Some(error);
        }
    }
    pub(super) fn query(
        &mut self,
        function: &str,
        obligation: &str,
        query: &str,
        declared: &[String],
    ) -> Answer {
        if let Some(error) = &self.failure {
            return Answer::Unknown(error.to_string());
        }
        match self.query_inner(function, obligation, query, declared) {
            Ok(answer) => answer,
            Err(error) => {
                let id = match &self.mode {
                    Mode::Generate(q) => q.len(),
                    Mode::Replay { next, .. } => *next,
                };
                let context = |why: String| format!("query #{id} {function} ({obligation}): {why}");
                let error = match error {
                    LinearError::Unsupported(why) => LinearError::Unsupported(context(why)),
                    LinearError::ResourceLimit(why) => LinearError::ResourceLimit(context(why)),
                    LinearError::NotCertified(why) => LinearError::NotCertified(context(why)),
                    LinearError::InvalidCertificate(why) => {
                        LinearError::InvalidCertificate(context(why))
                    }
                };
                let text = error.to_string();
                self.fail(error);
                Answer::Unknown(text)
            }
        }
    }
    fn query_inner(
        &mut self,
        function: &str,
        obligation: &str,
        query: &str,
        declared: &[String],
    ) -> LResult<Answer> {
        if declared.len() > linear::MAX_VARIABLES {
            return Err(limit("portable declared variable count"));
        }
        match &mut self.mode {
            Mode::Generate(queries) => {
                if queries.len() >= MAX_PORTABLE_QUERIES {
                    return Err(limit("portable query count"));
                }
                self.budget.metadata(function, obligation, query)?;
                let answer = solver::solve(query, declared, |_| {});
                let evidence = match &answer {
                    Answer::Unsat => QueryEvidence::Unsat(linear::certify_query(query)?),
                    Answer::Sat(values) => {
                        // Z3 supplied every declared Int/Bool variable,
                        // including auxiliary/havoc symbols. Canonical
                        // order is the BTreeMap's lexical key order.
                        let model = values
                            .iter()
                            .map(|(n, v)| (n.clone(), v.clone()))
                            .collect::<Vec<_>>();
                        linear::check_query_model(query, &model)?;
                        QueryEvidence::Sat(model)
                    }
                    Answer::Unknown(reason) => {
                        return Err(LinearError::NotCertified(reason.clone()));
                    }
                };
                self.budget.evidence(&evidence)?;
                queries.push(PortableQuery {
                    id: queries.len(),
                    function: function.into(),
                    obligation: obligation.into(),
                    query: query.into(),
                    evidence,
                });
                Ok(answer)
            }
            Mode::Replay { queries, next } => {
                let stored = queries
                    .get(*next)
                    .ok_or_else(|| invalid("missing portable query evidence"))?;
                if stored.id != *next
                    || stored.function != function
                    || stored.obligation != obligation
                    || stored.query != query
                {
                    return Err(invalid(&format!(
                        "portable query #{} does not match regenerated obligation",
                        *next
                    )));
                }
                // IMPORTANT: independently check the regenerated query,
                // never a stored claim. The exact ordered match above is
                // necessary but is not evidence that the answer is valid.
                let answer = match &stored.evidence {
                    QueryEvidence::Unsat(certificate) => {
                        linear::check_query_certificate(query, certificate)?;
                        Answer::Unsat
                    }
                    QueryEvidence::Sat(values) => {
                        linear::check_query_model(query, values)?;
                        Answer::Sat(values.iter().cloned().collect::<BTreeMap<_, _>>())
                    }
                };
                *next += 1;
                Ok(answer)
            }
        }
    }
}
fn canonical(program: &Program) -> LResult<Vec<u8>> {
    rable_mir::encode_program(program)
        .map_err(|e| LinearError::NotCertified(format!("canonical MIR encoding: {e}")))
}
fn admitted(report: Report) -> LResult<VerifiedProgram> {
    report.verified.ok_or_else(|| {
        let reason = report
            .findings
            .iter()
            .find(|f| f.verdict != crate::Verdict::Proved)
            .map(|f| format!("{}: {:?}: {}", f.function, f.verdict, f.obligation))
            .unwrap_or_else(|| "proof traversal did not admit program".into());
        LinearError::NotCertified(reason)
    })
}

/// Generate complete portable evidence for an independently checkable
/// linear proof. The result is untrusted data, never an admission token.
pub fn generate_portable(program: &Program) -> LResult<PortableProof> {
    let bytes = canonical(program)?;
    let mut oracle = Oracle {
        mode: Mode::Generate(vec![]),
        budget: Budget::new(bytes.len())?,
        failure: None,
    };
    let report = crate::verify_impl(program, None, Some(&mut oracle));
    if let Some(error) = oracle.failure {
        return Err(error);
    }
    let _ = admitted(report)?;
    let Mode::Generate(queries) = oracle.mode else {
        return Err(invalid("generation oracle mode mismatch"));
    };
    Ok(PortableProof {
        program: bytes,
        queries,
    })
}

/// Replay a portable proof without a solver. A fresh private admission
/// token is issued only when the exact original proof traversal completes
/// and consumes all independently checked evidence in order.
pub fn check_portable(program: &Program, proof: &PortableProof) -> LResult<VerifiedProgram> {
    let mut budget = Budget::new(proof.program.len())?;
    if proof.queries.len() > MAX_PORTABLE_QUERIES {
        return Err(limit("portable query count"));
    }
    for q in &proof.queries {
        budget.metadata(&q.function, &q.obligation, &q.query)?;
        budget.evidence(&q.evidence)?;
    }
    if canonical(program)? != proof.program {
        return Err(invalid("portable proof canonical MIR identity mismatch"));
    }
    let mut oracle = Oracle {
        mode: Mode::Replay {
            queries: &proof.queries,
            next: 0,
        },
        budget,
        failure: None,
    };
    let report = crate::verify_impl(program, None, Some(&mut oracle));
    if let Some(error) = oracle.failure {
        return Err(error);
    }
    // This token is still private until exact completeness is checked.
    let verified = admitted(report)?;
    let Mode::Replay { queries, next } = oracle.mode else {
        return Err(invalid("replay oracle mode mismatch"));
    };
    if next != queries.len() {
        return Err(invalid("extra portable query evidence after traversal"));
    }
    Ok(verified)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn aggregate_evidence_accounting_fails_closed_at_limits() {
        assert!(
            Budget {
                bytes: MAX_PORTABLE_BYTES,
                multipliers: 0
            }
            .charge(1)
            .is_err()
        );
        let evidence = QueryEvidence::Unsat(Certificate {
            branches: vec![linear::BranchCertificate {
                multipliers: vec![(0, 1)],
            }],
        });
        assert!(
            Budget {
                bytes: 0,
                multipliers: MAX_PORTABLE_MULTIPLIERS
            }
            .evidence(&evidence)
            .is_err()
        );
        let values = (0..=linear::MAX_VARIABLES)
            .map(|i| (format!("v{i}"), "0".to_string()))
            .collect();
        assert!(
            Budget::new(0)
                .unwrap()
                .evidence(&QueryEvidence::Sat(values))
                .is_err()
        );
    }
    #[test]
    fn replay_works_with_any_solver_call_forbidden() {
        let src = "#[total] fn h(x:u8)->u8 requires{x<10} ensures{result==x+1}{return x+1;} fn f(x:u8)->u8 requires{x<10} ensures{result==x+1}{let y:u8=h(x);if y>0{return y;}else{return 0;}}";
        let p = rable_mir::lower(&rable_syntax::parse(src).unwrap()).unwrap();
        let proof = generate_portable(&p).expect("generate evidence");
        crate::solver::without_solver(|| {
            let v = check_portable(&p, &proof).expect("independent replay");
            assert_eq!(v.program(), &p);
            let mut bad = proof.clone();
            bad.queries.pop();
            assert!(check_portable(&p, &bad).is_err());
        });
    }
}
