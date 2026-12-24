//! Cross-check the checked modular token and independent ordinary concrete
//! traces of the same typed application. No native admission follows.
#[path = "../../rable-semantics/tests/resource_record_builder.rs"]
mod record;

use rable_logic::{ResourceProofError, verify_resource_program};
use rable_mir::resource_program::{ResourceProgram, lower_source};
use rable_semantics::resource_reference::{Completion, Fault, ReserveResponse as R, run};

fn lower(source: &str) -> ResourceProgram {
    let syntax = rable_syntax::parse(source).expect("fixture parses");
    lower_source(&syntax).expect("fixture typed lowering")
}

fn change(old: &str, new: &str) -> ResourceProgram {
    assert_eq!(record::SOURCE.matches(old).count(), 1);
    lower(&record::SOURCE.replacen(old, new, 1))
}

fn expect_unknown(p: &ResourceProgram, helper: &str) {
    let error = verify_resource_program(p).expect_err("no token for unproved contract");
    assert!(
        matches!(&error, ResourceProofError::Unknown { function, .. }
            if p.functions[*function].name == helper),
        "{error:?}"
    );
}

#[test]
fn checked_record_token_matches_all_independent_traces() {
    let program = lower(record::SOURCE);
    let token = verify_resource_program(&program).expect("all resource functions proved");
    assert_eq!(token.program(), &program);
    assert_eq!(token.bounds().len(), program.functions.len());
    assert!(token.proof_queries() > 0);
    // The independently generated oracle is checked against actual typed
    // body execution on the immutable graph identified by the proof token.
    record::assert_traces(token.program());
    eprintln!(
        "{} functions, {} proof queries; all 8 concrete schedules match",
        token.program().functions.len(),
        token.proof_queries()
    );
}

#[test]
fn failed_identity_contract_has_closed_application_witness() {
    let p = change(
        "proof_len(result) == proof_len(old(v))",
        "proof_len(result) == proof_len(old(v)) + 1",
    );
    expect_unknown(&p, "identity");
    let report = run(&p, &[R::Available, R::Available], 65536).unwrap();
    // This is an independent concrete witness for this altered application.
    // The proof API itself conservatively classifies its SAT candidate Unknown.
    assert_eq!(report.completion, Completion::Fault(Fault::Postcondition));
}

#[test]
fn failed_reserve_denial_frame_has_concrete_witness() {
    let p = change(
        "ensures { result || proof_cap(v) == proof_cap(old(v)) }",
        "ensures { result || proof_cap(v) == proof_cap(old(v)) + 1 }",
    );
    expect_unknown(&p, "reserve_to");
    let report = run(&p, &[R::Denied], 65536).unwrap();
    assert_eq!(report.completion, Completion::Fault(Fault::Postcondition));
    assert_eq!(report.reserves_consumed, 1);
    // The actual denied primitive has not invented any capacity or bytes.
    assert!(report.live[0].bytes.is_empty());
    assert_eq!(report.live[0].capacity, 0);
}

#[test]
fn capacity_only_read_precondition_is_not_proved_by_passing_main_traces() {
    // All concrete reads in this particular main are initialized. The
    // helper's weaker precondition still permits states outside that sample.
    // There is no independent arbitrary helper-entry replay API here, so a
    // symbolic candidate must stay Unknown, not be claimed as a witness.
    let p = change(
        "requires { index < proof_len(v) }",
        "requires { index < proof_cap(v) }",
    );
    expect_unknown(&p, "inspect_byte");
    record::assert_traces(&p);
}
