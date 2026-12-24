//! Conservative proof admission for typed Rable MIR. See `PROOFS.md`.
mod calls;
mod engine;
mod replay;
mod solver;
mod term;
use rable_mir::{CheckId, Program};
use std::collections::BTreeSet;
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    Proved,
    Refuted,
    Unknown,
}
#[derive(Clone, Debug)]
pub struct Finding {
    pub function: String,
    pub obligation: String,
    pub verdict: Verdict,
    pub counterexample: Vec<(String, String)>,
}
#[derive(Clone, Debug)]
pub struct VerifiedProgram {
    program: Program,
    proved_checks: Vec<(String, CheckId)>,
}
impl VerifiedProgram {
    pub fn program(&self) -> &Program {
        &self.program
    }
    pub fn check_proved(&self, function: &str, check: CheckId) -> bool {
        self.proved_checks
            .iter()
            .any(|(f, c)| f == function && *c == check)
    }
}
#[derive(Clone, Debug)]
pub struct Report {
    pub verified: Option<VerifiedProgram>,
    pub findings: Vec<Finding>,
}
/// Classification of a query, not a proof verdict. SAT can mean ordinary
/// path feasibility, or a candidate counterexample requiring replay.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QueryOutcome {
    Unsat,
    Sat,
    Unknown,
}

/// A record of a real solver interaction; not an independently checkable
/// proof certificate and incapable of admitting code.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QueryRecord {
    pub id: usize,
    pub function: String,
    pub obligation: String,
    pub smtlib: String,
    pub outcome: QueryOutcome,
    pub detail: Option<String>,
}

const TRACE_LIMIT: usize = 64 * 1024 * 1024;
const TRACE_RECORD_LIMIT: usize = 8192;

#[derive(Default)]
struct Trace {
    records: Vec<QueryRecord>,
    used: usize,
}

impl Trace {
    fn has_room(&self, n: usize) -> bool {
        self.records.len() < TRACE_RECORD_LIMIT
            && self
                .used
                .checked_add(n)
                .is_some_and(|sum| sum <= TRACE_LIMIT)
    }
}

/// Verify without retaining solver queries.
pub fn verify(program: &Program) -> Report {
    verify_impl(program, None)
}

/// Verify and retain the actual SMT-LIB queries, in order. If recording would
/// exceed the trace's resource budget, verification terminates that operation
/// with Unknown, and the partial trace records all completed queries.
pub fn verify_with_trace(program: &Program) -> (Report, Vec<QueryRecord>) {
    let mut trace = Trace::default();
    let report = verify_impl(program, Some(&mut trace));
    (report, trace.records)
}

fn verify_impl(program: &Program, mut trace: Option<&mut Trace>) -> Report {
    let mut findings = vec![];
    let mut checks = vec![];
    let graph = match calls::Graph::build(program) {
        Ok(g) => g,
        Err(finding) => {
            return Report {
                verified: None,
                findings: vec![finding],
            };
        }
    };
    let mut admitted = BTreeSet::new();
    for f in &graph.order {
        if let Some(dep) = graph
            .dependencies(&f.name)
            .iter()
            .find(|name| !admitted.contains(*name))
        {
            findings.push(Finding {
                function: f.name.clone(),
                obligation: format!("callee {dep} was not admitted"),
                verdict: Verdict::Unknown,
                counterexample: vec![],
            });
            continue;
        }
        let (fs, ids) = engine::function(program, f, &graph, &admitted, trace.as_deref_mut());
        if fs.iter().all(|finding| finding.verdict == Verdict::Proved) {
            admitted.insert(f.name.as_str());
            checks.extend(ids.into_iter().map(|id| (f.name.clone(), id)));
        }
        findings.extend(fs);
    }
    let verified = findings
        .iter()
        .all(|x| x.verdict == Verdict::Proved)
        .then(|| VerifiedProgram {
            program: program.clone(),
            proved_checks: checks,
        });
    Report { verified, findings }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn trace_budget_exhaustion_cannot_issue_token() {
        let p = rable_mir::lower(&rable_syntax::parse("fn f()->i64 {return 1;}").unwrap()).unwrap();
        let mut trace = Trace {
            used: TRACE_LIMIT,
            records: vec![],
        };
        let r = verify_impl(&p, Some(&mut trace));
        assert!(r.verified.is_none());
        assert_eq!(r.findings[0].verdict, Verdict::Unknown);
        assert!(r.findings[0].obligation.contains("partial"));
        assert!(trace.records.is_empty());
        assert!(verify(&p).verified.is_some());
    }
}

pub mod kernel;

/// Named proof module front end.
pub mod surface;
