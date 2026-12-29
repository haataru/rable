#![cfg(all(
    feature = "own-o0-scalar-stream-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
//! Normal-library model feature, not a unit-test fixture producer.
//! Use independently named source locals and different literal bounds.
use rable_codegen::{
    OwnO0Error, OwnO0ScalarStreamPolicy, OwnO0ScalarStreamReserve,
    validate_experimental_own_scalar_stream,
};
use rable_logic::VerifiedStreamLoop;
use rable_semantics::stream_loop_reference::{Completion, Exit, Incomplete, ReadOutcome};

fn text(limit: u64) -> String {
    r#"
#[verified]
fn main() -> u64 effects [Alloc, Io]
    ensures { result == proof_read_ok_count() }
    ensures { proof_read_count() <= LIMIT }
{
    let mut collection: Vec<u8> = vec_empty::<u8>();
    let reserved: bool = vec_try_reserve(&mut collection, LIMIT);
    if reserved {
        let mut index: u64 = 0;
        let mut octet: u8 = 0;
        while index < LIMIT
            invariant { index <= LIMIT }
            invariant { index == proof_read_count() }
            invariant { index == proof_read_ok_count() }
            invariant { index == proof_len(&collection) }
            invariant { proof_cap(&collection) == LIMIT }
            invariant { proof_matches_successful_reads(&collection) }
            invariant { !proof_read_ended() }
            decreases { LIMIT - index }
        {
            let read_status: u8 = io_read_byte(&mut octet);
            index = index + 1;
            let read_ok: bool = read_status == 0;
            if read_ok {
                let inserted: bool = vec_try_push(&mut collection, octet);
                if inserted {
                } else {
                    vec_drop(collection);
                    return 0;
                }
            } else {
                break;
            }
        }
        let count: u64 = vec_len(&collection);
        vec_drop(collection);
        return count;
    }
    vec_drop(collection);
    return 0;
}
"#
    .replace("LIMIT", &limit.to_string())
}
fn proof(limit: u64) -> VerifiedStreamLoop {
    let program = rable_syntax::parse(&text(limit)).unwrap();
    let plan = rable_mir::stream_loop::lower_source(&program).unwrap();
    rable_logic::verify_bounded_stream(&plan).unwrap()
}
fn policy(reserve: OwnO0ScalarStreamReserve, reads: Vec<ReadOutcome>) -> OwnO0ScalarStreamPolicy {
    OwnO0ScalarStreamPolicy { reserve, reads }
}

#[test]
fn different_proved_bounded_sources_and_owned_policy_bind_exactly() {
    use OwnO0ScalarStreamReserve::{Available, Denied};
    use ReadOutcome::{Byte, Eof, Error};

    let p = proof(2);
    let replies = policy(Available, vec![Byte(0), Byte(255), Error]);
    let result = validate_experimental_own_scalar_stream(&p, replies.clone()).unwrap();
    assert_eq!(
        result.source_report().completion,
        Completion::Returned(Exit::BoundReached)
    );
    assert_eq!(result.source_report().returned_length(), Some(2));
    assert_eq!(
        result.source_report().prefix.as_ref().unwrap().bytes,
        [0, 255]
    );
    assert_eq!(result.source_report().reads.len(), 2);
    assert!(!result.source_report().owner_live);
    assert!(result.compared_cutpoints() > 8);
    assert_eq!(
        result.runtime_correspondence_counts(),
        (10, 131, 16, 18, 520, 10)
    );
    assert!(result.check_binding(&p, &replies).is_ok());
    assert!(matches!(
        result.check_binding(&p.clone(), &replies),
        Err(OwnO0Error::BindingRejected(_))
    ));
    assert!(matches!(
        result.check_binding(&p, &policy(Available, vec![Byte(0), Byte(1)])),
        Err(OwnO0Error::BindingRejected(_))
    ));

    let p = proof(5);
    let result =
        validate_experimental_own_scalar_stream(&p, policy(Available, vec![Byte(255), Eof, Error]))
            .unwrap();
    assert_eq!(
        result.source_report().completion,
        Completion::Returned(Exit::Eof)
    );
    assert_eq!(result.source_report().returned_length(), Some(1));
    assert_eq!(result.source_report().reads.len(), 2);
    let denied =
        validate_experimental_own_scalar_stream(&p, policy(Denied, vec![Byte(1)])).unwrap();
    assert_eq!(
        denied.source_report().completion,
        Completion::Returned(Exit::AllocationDenied)
    );
    assert!(denied.source_report().reads.is_empty());
    assert!(!denied.source_report().owner_live);

    let p = proof(13);
    let result =
        validate_experimental_own_scalar_stream(&p, policy(Available, vec![Byte(0), Byte(255)]))
            .unwrap();
    assert_eq!(
        result.source_report().completion,
        Completion::Incomplete(Incomplete::MissingReadResponse)
    );
    assert_eq!(result.source_report().returned_length(), None);
    assert_eq!(
        result.source_report().prefix.as_ref().unwrap().bytes,
        [0, 255]
    );
    assert!(result.source_report().owner_live);
    assert_eq!(
        result.runtime_correspondence_counts(),
        (10, 131, 16, 18, 520, 10)
    );
    let terminal =
        validate_experimental_own_scalar_stream(&p, policy(Available, vec![Error, Byte(255)]))
            .unwrap();
    assert_eq!(
        terminal.source_report().completion,
        Completion::Returned(Exit::ReadError)
    );
    assert_eq!(terminal.source_report().returned_length(), Some(0));
    assert_eq!(terminal.source_report().reads.len(), 1);

    let p = proof(63);
    let result = validate_experimental_own_scalar_stream(
        &p,
        policy(Available, (0..63).map(|i| Byte(i as u8)).collect()),
    )
    .unwrap();
    assert_eq!(result.source_report().returned_length(), Some(63));
    assert_eq!(result.source_report().reads.len(), 63);
    assert!(!result.source_report().owner_live);
}

#[test]
fn zero_bound_and_unsupported_source_or_policy_fail_closed() {
    use OwnO0ScalarStreamReserve::{Available, Denied};
    let p = proof(0);
    let result =
        validate_experimental_own_scalar_stream(&p, policy(Denied, vec![ReadOutcome::Eof]))
            .unwrap();
    assert_eq!(
        result.source_report().completion,
        Completion::Returned(Exit::BoundReached)
    );
    assert!(result.source_report().reads.is_empty());
    let p = proof(2);
    assert!(matches!(
        validate_experimental_own_scalar_stream(&p, policy(Available, vec![ReadOutcome::Eof; 5])),
        Err(OwnO0Error::RouteRejected(_))
    ));
    let too_large = rable_syntax::parse(&text(65)).unwrap();
    assert!(rable_mir::stream_loop::lower_source(&too_large).is_err());
    let mut wrong = rable_mir::stream_loop::StreamLoopPlan::canonical(2).unwrap();
    wrong.invariants.clear();
    assert!(rable_logic::verify_bounded_stream(&wrong).is_err());
}
