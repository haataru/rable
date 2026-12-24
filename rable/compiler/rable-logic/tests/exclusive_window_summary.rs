use rable_logic::{QueryOutcome, verify_with_trace};
use rable_mir::lower;
const SOURCE: &str = include_str!("../../../examples/exclusive-subslices/window_update.rb");
#[test]
fn exact_window_source_proof() {
    let p = lower(&rable_syntax::parse(SOURCE).unwrap()).unwrap();
    let (report, trace) = verify_with_trace(&p);
    for q in &trace {
        if q.outcome == QueryOutcome::Unknown {
            eprintln!(
                "{} {} {:?} size={} forall={} ite={}",
                q.function,
                q.obligation,
                q.detail,
                q.smtlib.len(),
                q.smtlib.matches("(forall").count(),
                q.smtlib.matches("(ite").count()
            );
            for l in q.smtlib.lines().filter(|l| l.len() > 10000) {
                eprintln!(
                    "large assert len={} forall={} ite={}",
                    l.len(),
                    l.matches("(forall").count(),
                    l.matches("(ite").count()
                );
            }
        }
    }
    let branch = trace
        .iter()
        .find(|q| q.function == "replace_in_window" && q.obligation == "feasible: bb12 -> bb13")
        .expect("checked nested-window branch");
    assert_eq!(branch.outcome, QueryOutcome::Sat);
    // This was formerly a quantified satisfiability query which returned
    // Unknown. Its actual capped slice frame is finite and exact.
    assert!(!branch.smtlib.contains("(forall") && !branch.smtlib.contains("(exists"));
    assert!(
        report.verified.is_some(),
        "{:?}",
        report
            .findings
            .iter()
            .filter(|f| f.verdict != rable_logic::Verdict::Proved)
            .collect::<Vec<_>>()
    );
    let token = report.verified.as_ref().unwrap();
    assert_eq!(token.program(), &p);
    // The source main observes the full backing frame (both outer
    // sentinels, nested writes, and every error-path frame) before return.
    assert_eq!(
        rable_semantics::execute(token.program(), "main", &[], 100_000),
        rable_semantics::Outcome::Returned(rable_semantics::Value::U32(42))
    );
}
