#![cfg(all(
    feature = "own-o0-scalar-stream-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
//! Normal-library model feature, not a unit-test fixture producer.
//! Use independently named source locals and different literal bounds.
use rable_codegen::{
    OwnO0Error, OwnO0ScalarStreamCoveragePhase, OwnO0ScalarStreamPolicy, OwnO0ScalarStreamReserve,
    compile_experimental_own_scalar_stream_linked, validate_experimental_own_scalar_stream,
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
    proof_source(&text(limit))
}
fn proof_source(source: &str) -> VerifiedStreamLoop {
    let program = rable_syntax::parse(source).unwrap();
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

#[test]
fn normal_linked_scalar_artifact_preserves_exact_source_policy_and_typed_pending() {
    use OwnO0ScalarStreamReserve::{Available, Denied};
    use ReadOutcome::{Byte, Eof, Error};

    // Distinct independently parsed source names, same canonical plan and
    // selected model result. Even equal image data does not bind another
    // original borrowed proof identity.
    let first = proof(5);
    let renamed = text(5)
        .replace("collection", "collection_alt")
        .replace("octet", "octet_alt")
        .replace("index", "index_alt");
    let other = proof_source(&renamed);
    let response = policy(Available, vec![Byte(0), Eof, Error]);
    let a = compile_experimental_own_scalar_stream_linked(&first, response.clone()).unwrap();
    let b = compile_experimental_own_scalar_stream_linked(&other, response.clone()).unwrap();
    assert_eq!(a.bytes(), b.bytes());
    assert_eq!(&a.bytes()[..4], b"\x7fELF");
    assert_eq!(a.report().source_report(), b.report().source_report());
    assert_eq!(
        a.report().runtime_correspondence_counts(),
        (10, 131, 16, 18, 520, 10)
    );
    assert_eq!(a.report().source_report().returned_length(), Some(1));
    assert!(a.check_binding(&first, &response).is_ok());
    assert!(a.check_binding(&other, &response).is_err());
    assert!(a.check_binding(&first.clone(), &response).is_err());
    // Unused suffix is explicitly bound even when its value is not read.
    assert!(
        a.check_binding(&first, &policy(Available, vec![Byte(0), Eof, Byte(7)]))
            .is_err()
    );
    assert!(
        a.check_binding(&first, &policy(Denied, response.reads.clone()))
            .is_err()
    );
    let report_only = validate_experimental_own_scalar_stream(&first, response.clone()).unwrap();
    assert_eq!(report_only.source_report(), a.report().source_report());
    assert_eq!(
        report_only.compared_cutpoints(),
        a.report().compared_cutpoints()
    );

    // A different bound can have identical returned length but must emit
    // genuinely different code and retain original source-specific evidence.
    let different = proof(7);
    let c = compile_experimental_own_scalar_stream_linked(&different, response).unwrap();
    assert_eq!(c.report().source_report().returned_length(), Some(1));
    assert_ne!(a.bytes(), c.bytes());

    // The identical source emits the identical image for a missing-read
    // schedule, but the model report remains explicitly incomplete and live.
    let pending = policy(Available, vec![Byte(0), Byte(255)]);
    let d = compile_experimental_own_scalar_stream_linked(&first, pending.clone()).unwrap();
    assert_eq!(a.bytes(), d.bytes());
    assert_eq!(
        d.report().source_report().completion,
        Completion::Incomplete(Incomplete::MissingReadResponse)
    );
    assert_eq!(d.report().source_report().returned_length(), None);
    assert_eq!(
        d.report().source_report().prefix.as_ref().unwrap().bytes,
        [0, 255]
    );
    assert!(d.report().source_report().owner_live);
    assert!(d.check_binding(&first, &pending).is_ok());
    assert!(matches!(
        compile_experimental_own_scalar_stream_linked(&first, policy(Available, vec![Eof; 8])),
        Err(OwnO0Error::RouteRejected(_))
    ));
}

#[test]
fn exact_normal_original_scalar_validate_corpus_zero_nonfixture_and_maximum() {
    use OwnO0ScalarStreamCoveragePhase as Phase;
    use OwnO0ScalarStreamReserve::{Available, Denied};
    use ReadOutcome::{Byte, Eof, Error};
    for n in [0, 5, 64] {
        let proof = proof(n);
        let selected = policy(Available, if n == 0 { vec![Eof] } else { vec![] });
        let artifact =
            compile_experimental_own_scalar_stream_linked(&proof, selected.clone()).unwrap();
        let coverage = artifact.validate_original_policy_corpus(&proof).unwrap();
        let completed = 4 * (n + 2) + 2;
        assert_eq!(coverage.completed_cases() as u64, completed);
        assert_eq!(coverage.missing_cases() as u64, n);
        assert_eq!(coverage.rejected_policies().len(), 2);
        assert!(coverage.completed_decoded_instructions() > 0);
        let mut expected = Vec::new();
        for length in 0..=n + 1 {
            for (phase, terminal) in [
                (Phase::LegacyEof { length }, Eof),
                (Phase::LegacyError { length }, Error),
            ] {
                for reserve in [Denied, Available] {
                    let mut reads = (0..length)
                        .map(|i| Byte(((i * 73 + length * 17) & 255) as u8))
                        .collect::<Vec<_>>();
                    reads.push(terminal);
                    expected.push((phase, policy(reserve, reads)));
                }
            }
        }
        for reserve in [Denied, Available] {
            expected.push((Phase::LegacyInitialError, policy(reserve, vec![Error])));
        }
        for length in 0..n {
            expected.push((
                Phase::MissingPrefix { length },
                policy(
                    Available,
                    (0..length)
                        .map(|i| Byte(((i * 73 + length * 17) & 255) as u8))
                        .collect(),
                ),
            ));
        }
        assert_eq!(coverage.rows().len(), expected.len());
        for (i, (row, (phase, policy))) in coverage.rows().iter().zip(expected).enumerate() {
            assert_eq!(row.ordinal(), i);
            assert_eq!(row.phase(), phase);
            assert_eq!(row.policy(), &policy);
            assert!(row.compared_cutpoints() > 0);
            if let Phase::MissingPrefix { length } = phase {
                let source = row.source_report();
                assert_eq!(
                    source.completion,
                    Completion::Incomplete(Incomplete::MissingReadResponse)
                );
                assert_eq!(source.reads.len() as u64, length);
                assert!(source.owner_live);
                assert!(source.returned_length().is_none());
                assert!(row.completed_observation().is_none());
                assert!(
                    row.missing_read_diagnostic()
                        .unwrap()
                        .starts_with("stream read schedule exhausted (inconclusive) at 0x")
                );
            } else {
                let source = row.source_report();
                let actual = row.completed_observation().unwrap();
                assert!(row.missing_read_diagnostic().is_none());
                assert_eq!(source.returned_length(), Some(actual.elf.exit_arg));
                assert_eq!(actual.elf.exit, actual.elf.exit_arg as u8);
                assert!(!source.owner_live);
            }
        }
        for (bad, reason) in coverage.rejected_policies() {
            assert_eq!(bad.reads.len() as u64, n + 3);
            assert_eq!(
                reason,
                "canonical scalar stream policy outside original bound"
            );
        }
        // The original artifact and selected one-policy report are unchanged;
        // complete corpus evidence does not promote a selected pending row.
        assert!(artifact.report().check_binding(&proof, &selected).is_ok());
        if n > 0 {
            assert_eq!(
                artifact.report().source_report().completion,
                Completion::Incomplete(Incomplete::MissingReadResponse)
            );
        }
        if n == 5 {
            coverage.check_binding(&artifact, &proof).unwrap();
            assert!(coverage.check_binding(&artifact, &proof.clone()).is_err());
        }
    }
}
