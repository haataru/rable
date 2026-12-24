//! Conservative proof admission for typed Rable MIR. See `PROOFS.md`.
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
    let mut names = BTreeSet::new();
    if program.functions.is_empty() {
        findings.push(Finding {
            function: String::new(),
            obligation: "empty program".into(),
            verdict: Verdict::Unknown,
            counterexample: vec![],
        });
    }
    for f in &program.functions {
        if !names.insert(&f.name) {
            findings.push(Finding {
                function: f.name.clone(),
                obligation: "duplicate function name".into(),
                verdict: Verdict::Unknown,
                counterexample: vec![],
            });
            continue;
        }
        let (fs, ids) = engine::function(f, trace.as_deref_mut());
        findings.extend(fs);
        checks.extend(ids.into_iter().map(|id| (f.name.clone(), id)));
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
